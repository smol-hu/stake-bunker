//! Fixture and helpers shared by the stake-action tests (execute_stake, execute_oneshot):
//! a 3-key threshold-2 bunker with a locked stake in its custody, account lists, error
//! classifiers that tell bunker errors from stake-program errors, and v1 transaction support.

use super::{approve_all, budget, Harness, PROGRAM_ID};
use solana_instruction::{error::InstructionError, AccountMeta};
use solana_keypair::Keypair;
use solana_pubkey::Pubkey;
use solana_sdk_ids::{stake as stake_program, sysvar};
use solana_signer::Signer;
use solana_stake_interface::error::StakeError;
use solana_transaction_error::TransactionError;
use stake_bunker_cli::{
    falcon_keys::FalconKey,
    tx::{bunker_pda, ix_add_key, ix_execute, ix_finalize, ix_init},
};
use stake_bunker_core::Action;
use stake_bunker_program::{state::Bunker, BunkerError};

pub const ID: [u8; 32] = [42; 32];
pub const SOL: u64 = 1_000_000_000;
pub const STAKE_LOG: &str = "Program Stake11111111111111111111111111111111111111 failed";

pub type Res = litesvm::types::TransactionResult;

// ---------------------------------------------------------------- fixture

pub struct Fixture {
    pub h: Harness,
    pub keys: Vec<FalconKey>,
    pub bunker: Pubkey,
    /// Withdrawer and staker of `stake`. In the attacker tests this key is stolen.
    pub w: Keypair,
    /// Locked stake (lockup MAX/MAX) whose custodian is the bunker PDA.
    pub stake: Pubkey,
}

/// Bunker with 3 keys, threshold 2, and one locked stake account in its custody.
pub fn setup() -> Fixture {
    let mut h = Harness::new();
    let me = Keypair::new();
    let keys: Vec<FalconKey> = (0..3).map(|_| FalconKey::generate()).collect();
    let bunker = init_bunker(&mut h, &me, &keys, 2);
    let w = Keypair::new();
    let total = h.rent_reserve() + 2 * SOL;
    let stake = h.create_locked_stake(&w, bunker, total);
    Fixture { h, keys, bunker, w, stake }
}

pub fn init_bunker(h: &mut Harness, me: &Keypair, keys: &[FalconKey], threshold: u8) -> Pubkey {
    let n = keys.len() as u8;
    h.send(&[ix_init(&PROGRAM_ID, &h.payer.pubkey(), &me.pubkey(), &ID, threshold, n)], &[me])
        .unwrap();
    for (i, k) in keys.iter().enumerate() {
        h.send(&[ix_add_key(&PROGRAM_ID, &me.pubkey(), &ID, i as u8, &k.pk)], &[me]).unwrap();
    }
    h.send(&[ix_finalize(&PROGRAM_ID, &me.pubkey(), &ID)], &[me]).unwrap();
    bunker_pda(&PROGRAM_ID, &me.pubkey(), &ID).0
}

#[derive(Debug, PartialEq, Clone, Copy)]
pub struct St {
    pub pending: u8,
    pub approvals: u8,
    pub nonce: u64,
    pub pn: u64,
    pub hash: [u8; 32],
}

impl Fixture {
    pub fn st(&self) -> St {
        let d = self.h.svm.get_account(&self.bunker).unwrap().data;
        let b = Bunker::from_bytes(&d).unwrap();
        St {
            pending: b.pending,
            approvals: b.approvals,
            nonce: b.nonce(),
            pn: b.proposal_nonce(),
            hash: b.pending_hash,
        }
    }
    pub fn approve_all(&mut self, a: &Action, idxs: &[usize]) -> [u8; 32] {
        approve_all(&mut self.h, &self.bunker, &self.keys, a, idxs)
    }
    pub fn exec(&mut self, a: &Action, accounts: &[AccountMeta], signers: &[&Keypair]) -> Res {
        let ix = ix_execute(&PROGRAM_ID, &self.bunker, a, accounts);
        self.h.send(&[budget(), ix], signers)
    }
    pub fn reserve(&self) -> u64 {
        self.h.rent_reserve()
    }
    /// Delegate `stake`, let it activate, deactivate it and let it cool down.
    pub fn delegate_and_deactivate(&mut self, stake: &Pubkey) {
        let vote = self.h.create_vote_account();
        self.h.delegate(stake, &self.w, &vote).expect("delegate");
        self.h.warp_epochs(2);
        self.h.deactivate(stake, &self.w).expect("deactivate");
        self.h.warp_epochs(2);
    }
}

// ---------------------------------------------------------------- account lists

pub fn withdraw_accounts(stake: &Pubkey, recipient: &Pubkey, withdrawer: &Pubkey) -> Vec<AccountMeta> {
    vec![
        AccountMeta::new(*stake, false),
        AccountMeta::new(*recipient, false),
        AccountMeta::new_readonly(sysvar::clock::ID, false),
        AccountMeta::new_readonly(sysvar::stake_history::ID, false),
        AccountMeta::new_readonly(*withdrawer, true),
        AccountMeta::new_readonly(stake_program::ID, false),
    ]
}

pub fn authorize_accounts(stake: &Pubkey, withdrawer: &Pubkey) -> Vec<AccountMeta> {
    vec![
        AccountMeta::new(*stake, false),
        AccountMeta::new_readonly(sysvar::clock::ID, false),
        AccountMeta::new_readonly(*withdrawer, true),
        AccountMeta::new_readonly(stake_program::ID, false),
    ]
}

pub fn lockup_accounts(stake: &Pubkey) -> Vec<AccountMeta> {
    vec![AccountMeta::new(*stake, false), AccountMeta::new_readonly(stake_program::ID, false)]
}

pub fn withdraw(stake: &Pubkey, recipient: &Pubkey, lamports: u64) -> Action {
    Action::Withdraw { stake: stake.to_bytes(), recipient: recipient.to_bytes(), lamports }
}

pub fn set_lockup(stake: &Pubkey, unix_ts: Option<i64>, epoch: Option<u64>, custodian: Option<Pubkey>) -> Action {
    Action::SetLockup { stake: stake.to_bytes(), unix_ts, epoch, custodian: custodian.map(|c| c.to_bytes()) }
}

// ---------------------------------------------------------------- errors

pub fn failed(res: Res) -> (InstructionError, Vec<String>) {
    let f = res.expect_err("expected failure");
    match f.err {
        TransactionError::InstructionError(_, e) => (e, f.meta.logs),
        other => panic!("unexpected tx error: {other:?}"),
    }
}

/// An error raised by our program itself (not by the stake program inside a CPI).
/// Needed because custom codes overlap: e.g. `BunkerError::NotFinalized` and
/// `StakeError::LockupInForce` are both `Custom(1)`.
pub fn bunker_err(res: Res) -> InstructionError {
    let (e, logs) = failed(res);
    assert!(!logs.iter().any(|l| l.starts_with(STAKE_LOG)), "stake program failed: {logs:#?}");
    e
}

/// An error raised by the native stake program (directly or inside our CPI).
pub fn stake_err(res: Res) -> InstructionError {
    let (e, logs) = failed(res);
    assert!(logs.iter().any(|l| l.starts_with(STAKE_LOG)), "stake program did not fail: {logs:#?}");
    e
}

/// What `ProgramError::NotEnoughAccountKeys` arrives as (the variant is deprecated in
/// favour of `MissingAccount`, but the runtime still maps the program error to it).
#[allow(deprecated)]
pub const NOT_ENOUGH_ACCOUNT_KEYS: InstructionError = InstructionError::NotEnoughAccountKeys;

pub fn is(e: BunkerError) -> InstructionError {
    InstructionError::Custom(e as u32)
}

pub fn stake_is(e: StakeError) -> InstructionError {
    InstructionError::Custom(e as u32)
}

// ---------------------------------------------------------------- stake account view

/// The `Meta` of a stake account (StakeStateV2::Initialized or ::Stake), read from the
/// bincode layout: tag u32 | rent_exempt_reserve u64 | staker 32 | withdrawer 32 |
/// unix_timestamp i64 | epoch u64 | custodian 32.
#[derive(Debug, PartialEq)]
pub struct Meta {
    pub staker: Pubkey,
    pub withdrawer: Pubkey,
    pub unix_ts: i64,
    pub epoch: u64,
    pub custodian: Pubkey,
}

pub fn meta(h: &Harness, stake: &Pubkey) -> Meta {
    let d = h.svm.get_account(stake).expect("stake account").data;
    let tag = u32::from_le_bytes(d[0..4].try_into().unwrap());
    assert!(tag == 1 || tag == 2, "not initialized/delegated: {tag}");
    let pk = |o: usize| Pubkey::new_from_array(d[o..o + 32].try_into().unwrap());
    Meta {
        staker: pk(12),
        withdrawer: pk(44),
        unix_ts: i64::from_le_bytes(d[76..84].try_into().unwrap()),
        epoch: u64::from_le_bytes(d[84..92].try_into().unwrap()),
        custodian: pk(92),
    }
}

