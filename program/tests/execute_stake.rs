//! Execute for the stake actions (Withdraw, AuthorizeWithdrawer, SetLockup): the bunker PDA
//! signs the native stake instruction as the lockup custodian. Plus the attacker suite: an
//! attacker holding the withdraw (and staker) key but no Falcon key cannot move funds.

mod common;

use common::{approve_all, budget, for_variant, stake::*, variant, PROGRAM_ID};
use solana_instruction::{error::InstructionError, AccountMeta};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_pubkey::Pubkey;
use solana_sdk_ids::{stake as stake_program, sysvar};
use solana_signer::Signer;
use solana_stake_interface::{
    error::StakeError,
    instruction::{self as stake_ix, LockupArgs},
    state::{Authorized, Lockup, StakeAuthorize},
};
use solana_transaction::Transaction;
use stake_bunker_cli::{
    falcon_keys::FalconKey,
    tx::{ix_execute, ix_propose},
};
use stake_bunker_core::{action_hash, approval_message, Action};
use stake_bunker_program::BunkerError;


// ---------------------------------------------------------------- happy paths

#[test]
fn withdraw_with_quorum_and_withdrawer_succeeds() {
    let mut f = setup();
    let stake = f.stake;
    f.delegate_and_deactivate(&stake);
    let to = Pubkey::new_unique();
    let all = f.h.balance(&stake);
    let a = withdraw(&stake, &to, all);
    f.approve_all(&a, &[0, 1]);
    let before = f.st();
    let w = f.w.insecure_clone();
    f.exec(&a, &withdraw_accounts(&stake, &to, &w.pubkey()), &[&w]).expect("execute withdraw");
    assert_eq!(f.h.balance(&to), all);
    assert_eq!(f.h.balance(&stake), 0);
    let after = f.st();
    assert_eq!((after.pending, after.approvals), (0, 0));
    assert_eq!(after.nonce, before.nonce + 1);
}

#[test]
fn withdraw_with_keys_0_and_2_succeeds() {
    // key 1 is lost: the other two still reach quorum. The recipient is the withdrawer's
    // own wallet (one account, writable and signing).
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let a = withdraw(&stake, &w.pubkey(), SOL);
    f.approve_all(&a, &[2, 0]);
    assert_eq!(f.st().approvals, 0b101);
    let before = f.h.balance(&w.pubkey());
    f.exec(&a, &withdraw_accounts(&stake, &w.pubkey(), &w.pubkey()), &[&w]).expect("execute withdraw");
    assert_eq!(f.h.balance(&w.pubkey()), before + SOL);
    assert_eq!(f.st().pending, 0);
}

#[test]
fn withdraw_active_stake_reverts_and_keeps_pending() {
    let mut f = setup();
    let (stake, to) = (f.stake, Pubkey::new_unique());
    let vote = f.h.create_vote_account();
    f.h.delegate(&stake, &f.w, &vote).expect("delegate");
    f.h.warp_epochs(2);
    // everything above the rent reserve is delegated and active: nothing is withdrawable
    let a = withdraw(&stake, &to, SOL);
    f.approve_all(&a, &[0, 1]);
    let before = f.st();
    let w = f.w.insecure_clone();
    let accts = withdraw_accounts(&stake, &to, &w.pubkey());
    let r = f.exec(&a, &accts, &[&w]);
    assert_eq!(stake_err(r), InstructionError::InsufficientFunds);
    // the whole tx reverted: proposal, approvals and both nonces unchanged
    assert_eq!(f.st(), before);
    assert_eq!((before.pending, before.approvals), (1, 0b011));
    assert_eq!(f.h.balance(&to), 0);

    // the same approved action executes once the stake has cooled down
    f.h.deactivate(&stake, &f.w).expect("deactivate");
    f.h.warp_epochs(2);
    f.exec(&a, &accts, &[&w]).expect("execute after cooldown");
    assert_eq!(f.h.balance(&to), SOL);
    assert_eq!(f.st().pending, 0);
}

#[test]
fn authorize_withdrawer_with_quorum_succeeds() {
    let mut f = setup();
    let stake = f.stake;
    let new_w = Keypair::new();
    let a = Action::AuthorizeWithdrawer { stake: stake.to_bytes(), new_withdrawer: new_w.pubkey().to_bytes() };
    f.approve_all(&a, &[0, 1]);
    let w = f.w.insecure_clone();
    f.exec(&a, &authorize_accounts(&stake, &w.pubkey()), &[&w]).expect("execute authorize");
    let m = meta(&f.h, &stake);
    assert_eq!(m.withdrawer, new_w.pubkey());
    assert_eq!(m.staker, w.pubkey());
    assert_eq!(m.custodian, f.bunker, "lockup untouched");
    assert_eq!(f.st().pending, 0);

    // the new withdrawer (with the bunker) can withdraw; the old one cannot
    let to = Pubkey::new_unique();
    let a = withdraw(&stake, &to, SOL);
    f.approve_all(&a, &[1, 2]);
    let r = f.exec(&a, &withdraw_accounts(&stake, &to, &w.pubkey()), &[&w]);
    assert_eq!(stake_err(r), InstructionError::MissingRequiredSignature);
    f.exec(&a, &withdraw_accounts(&stake, &to, &new_w.pubkey()), &[&new_w]).expect("new withdrawer");
    assert_eq!(f.h.balance(&to), SOL);
}

#[test]
fn unlock_via_set_lockup_then_withdrawer_alone_can_withdraw() {
    let mut f = setup();
    let stake = f.stake;
    let a = set_lockup(&stake, Some(0), Some(0), None);
    f.approve_all(&a, &[0, 1]);
    f.exec(&a, &lockup_accounts(&stake), &[]).expect("execute set_lockup");
    let m = meta(&f.h, &stake);
    assert_eq!((m.unix_ts, m.epoch, m.custodian), (0, 0, f.bunker));

    let to = Pubkey::new_unique();
    let ix = stake_ix::withdraw(&stake, &f.w.pubkey(), &to, SOL, None);
    let w = f.w.insecure_clone();
    f.h.send(&[ix], &[&w]).expect("withdrawer alone after unlock");
    assert_eq!(f.h.balance(&to), SOL);
}

#[test]
fn migrate_custodian_to_other_pubkey() {
    let mut f = setup();
    let stake = f.stake;
    let x = Keypair::new();
    let a = set_lockup(&stake, None, None, Some(x.pubkey()));
    f.approve_all(&a, &[0, 1]);
    f.exec(&a, &lockup_accounts(&stake), &[]).expect("execute set_lockup(custodian)");
    let m = meta(&f.h, &stake);
    assert_eq!((m.unix_ts, m.epoch, m.custodian), (i64::MAX, u64::MAX, x.pubkey()));

    // X + withdrawer can withdraw
    let w = f.w.insecure_clone();
    let to = Pubkey::new_unique();
    let ix = stake_ix::withdraw(&stake, &w.pubkey(), &to, SOL, Some(&x.pubkey()));
    f.h.send(&[ix], &[&w, &x]).expect("X co-signed withdraw");
    assert_eq!(f.h.balance(&to), SOL);

    // the bunker no longer can: its signature is not the custodian's
    let to2 = Pubkey::new_unique();
    let a = withdraw(&stake, &to2, SOL / 2);
    f.approve_all(&a, &[0, 2]);
    let r = f.exec(&a, &withdraw_accounts(&stake, &to2, &w.pubkey()), &[&w]);
    assert_eq!(stake_err(r), stake_is(StakeError::LockupInForce));
    // nor change the lockup back
    let a = set_lockup(&stake, None, None, Some(f.bunker));
    f.approve_all(&a, &[0, 2]);
    let r = f.exec(&a, &lockup_accounts(&stake), &[]);
    assert_eq!(stake_err(r), InstructionError::MissingRequiredSignature);
    assert_eq!(f.h.balance(&to2), 0);
    assert_eq!(meta(&f.h, &stake).custodian, x.pubkey());
}

// ---------------------------------------------------------------- account checks

#[test]
fn account_mismatch_rejected() {
    let mut f = setup();
    let stake = f.stake;
    // a second stake account in the same bunker's custody, same withdrawer
    let total = f.reserve() + 2 * SOL;
    let w = f.w.insecure_clone();
    let other = f.h.create_locked_stake(&w, f.bunker, total);
    let to = Pubkey::new_unique();

    // Withdraw: wrong stake, wrong recipient
    let a = withdraw(&stake, &to, SOL);
    f.approve_all(&a, &[0, 1]);
    let r = f.exec(&a, &withdraw_accounts(&other, &to, &w.pubkey()), &[&w]);
    assert_eq!(bunker_err(r), is(BunkerError::AccountMismatch));
    let thief = Pubkey::new_unique();
    let r = f.exec(&a, &withdraw_accounts(&stake, &thief, &w.pubkey()), &[&w]);
    assert_eq!(bunker_err(r), is(BunkerError::AccountMismatch));

    // AuthorizeWithdrawer: wrong stake
    let a = Action::AuthorizeWithdrawer { stake: stake.to_bytes(), new_withdrawer: [9; 32] };
    f.approve_all(&a, &[0, 1]);
    let r = f.exec(&a, &authorize_accounts(&other, &w.pubkey()), &[&w]);
    assert_eq!(bunker_err(r), is(BunkerError::AccountMismatch));

    // SetLockup: wrong stake
    let a = set_lockup(&stake, Some(0), Some(0), None);
    f.approve_all(&a, &[0, 1]);
    let r = f.exec(&a, &lockup_accounts(&other), &[]);
    assert_eq!(bunker_err(r), is(BunkerError::AccountMismatch));

    // nothing moved or changed
    assert_eq!(f.h.balance(&to) + f.h.balance(&thief), 0);
    assert_eq!(f.h.balance(&other), total);
    assert_eq!(meta(&f.h, &other).epoch, u64::MAX);
    assert_eq!(meta(&f.h, &stake).epoch, u64::MAX);
    assert_eq!(f.st().pending, 1);
}

#[test]
fn account_count_is_strict() {
    let mut f = setup();
    let stake = f.stake;
    let w = f.w.insecure_clone();
    let to = Pubkey::new_unique();
    let extra = AccountMeta::new_readonly(Pubkey::new_unique(), false);

    let a = withdraw(&stake, &to, SOL);
    f.approve_all(&a, &[0, 1]);
    let accts = withdraw_accounts(&stake, &to, &w.pubkey());
    let r = f.exec(&a, &accts[..5], &[&w]);
    assert_eq!(bunker_err(r), NOT_ENOUGH_ACCOUNT_KEYS);
    let r = f.exec(&a, &[&accts[..], &[extra.clone()]].concat(), &[&w]);
    assert_eq!(bunker_err(r), InstructionError::InvalidAccountData);

    let a = Action::AuthorizeWithdrawer { stake: stake.to_bytes(), new_withdrawer: [9; 32] };
    f.approve_all(&a, &[0, 1]);
    let accts = authorize_accounts(&stake, &w.pubkey());
    let r = f.exec(&a, &accts[..3], &[&w]);
    assert_eq!(bunker_err(r), NOT_ENOUGH_ACCOUNT_KEYS);
    let r = f.exec(&a, &[&accts[..], &[extra.clone()]].concat(), &[&w]);
    assert_eq!(bunker_err(r), InstructionError::InvalidAccountData);

    let a = set_lockup(&stake, Some(0), Some(0), None);
    f.approve_all(&a, &[0, 1]);
    let accts = lockup_accounts(&stake);
    let r = f.exec(&a, &accts[..1], &[]);
    assert_eq!(bunker_err(r), NOT_ENOUGH_ACCOUNT_KEYS);
    let r = f.exec(&a, &[&accts[..], &[extra.clone()]].concat(), &[]);
    assert_eq!(bunker_err(r), InstructionError::InvalidAccountData);

    // key operations take only the bunker
    let a = Action::SetThreshold { threshold: 3 };
    f.approve_all(&a, &[0, 1]);
    let r = f.exec(&a, &[extra.clone()], &[]);
    assert_eq!(bunker_err(r), InstructionError::InvalidAccountData);
    let a = Action::ReplaceKey { index: 1, raw_pk: FalconKey::generate().pk };
    f.approve_all(&a, &[0, 1]);
    let r = f.exec(&a, &[extra], &[]);
    assert_eq!(bunker_err(r), InstructionError::InvalidAccountData);
    f.exec(&a, &[], &[]).expect("bunker only");

    assert_eq!(f.h.balance(&to), 0);
}

#[test]
fn sysvars_program_signer_and_writable_checked() {
    let mut f = setup();
    let stake = f.stake;
    let w = f.w.insecure_clone();
    let to = Pubkey::new_unique();
    let a = withdraw(&stake, &to, SOL);
    f.approve_all(&a, &[0, 1]);
    let good = withdraw_accounts(&stake, &to, &w.pubkey());
    let with = |i: usize, m: AccountMeta| {
        let mut v = good.clone();
        v[i] = m;
        v
    };
    let ro = |k: Pubkey| AccountMeta::new_readonly(k, false);

    // clock and stake_history swapped / replaced
    let r = f.exec(&a, &with(2, ro(sysvar::stake_history::ID)), &[&w]);
    assert_eq!(bunker_err(r), InstructionError::InvalidArgument);
    let r = f.exec(&a, &with(3, ro(sysvar::clock::ID)), &[&w]);
    assert_eq!(bunker_err(r), InstructionError::InvalidArgument);
    // not the stake program
    let r = f.exec(&a, &with(5, ro(solana_sdk_ids::system_program::ID)), &[&w]);
    assert_eq!(bunker_err(r), InstructionError::IncorrectProgramId);
    // withdrawer present but not signing
    let r = f.exec(&a, &with(4, ro(w.pubkey())), &[]);
    assert_eq!(bunker_err(r), InstructionError::MissingRequiredSignature);
    // stake / recipient not writable
    let r = f.exec(&a, &with(0, ro(stake)), &[&w]);
    assert_eq!(bunker_err(r), InstructionError::InvalidArgument);
    let r = f.exec(&a, &with(1, ro(to)), &[&w]);
    assert_eq!(bunker_err(r), InstructionError::InvalidArgument);

    // AuthorizeWithdrawer / SetLockup: same checks on their lists
    let b = Action::AuthorizeWithdrawer { stake: stake.to_bytes(), new_withdrawer: [9; 32] };
    f.approve_all(&b, &[0, 1]);
    let mut v = authorize_accounts(&stake, &w.pubkey());
    v[1] = ro(sysvar::stake_history::ID);
    assert_eq!(bunker_err(f.exec(&b, &v, &[&w])), InstructionError::InvalidArgument);
    let mut v = authorize_accounts(&stake, &w.pubkey());
    v[2] = ro(w.pubkey());
    assert_eq!(bunker_err(f.exec(&b, &v, &[])), InstructionError::MissingRequiredSignature);
    let mut v = authorize_accounts(&stake, &w.pubkey());
    v[3] = ro(solana_sdk_ids::vote::ID);
    assert_eq!(bunker_err(f.exec(&b, &v, &[&w])), InstructionError::IncorrectProgramId);

    let c = set_lockup(&stake, Some(0), Some(0), None);
    f.approve_all(&c, &[0, 1]);
    let r = f.exec(&c, &[ro(stake), ro(stake_program::ID)], &[]);
    assert_eq!(bunker_err(r), InstructionError::InvalidArgument);
    let r = f.exec(&c, &[AccountMeta::new(stake, false), ro(solana_sdk_ids::system_program::ID)], &[]);
    assert_eq!(bunker_err(r), InstructionError::IncorrectProgramId);

    assert_eq!(f.st().pending, 1);
    assert_eq!(f.h.balance(&to), 0);
}

#[test]
fn stake_account_checks_run_in_order() {
    // Every account wrong at once, then fixed one at a time: each step reports the next
    // check in order (stake named, stake writable, recipient named, recipient writable,
    // clock, stake_history, withdrawer signs, stake program). Pins the order between checks with
    // DISTINCT errors (checks sharing an error code are not distinguishable), across variants.
    let mut f = setup();
    let stake = f.stake;
    let w = f.w.insecure_clone();
    let to = Pubkey::new_unique();
    let other = Pubkey::new_unique();
    let ro = |k: Pubkey| AccountMeta::new_readonly(k, false);
    let wr = |k: Pubkey| AccountMeta::new(k, false);
    let ia = InstructionError::InvalidArgument;
    let mismatch = is(BunkerError::AccountMismatch);

    let a = withdraw(&stake, &to, SOL);
    f.approve_all(&a, &[0, 1]);
    let mut v = vec![
        ro(other),
        ro(other),
        ro(sysvar::stake_history::ID),
        ro(sysvar::clock::ID),
        ro(w.pubkey()),
        ro(solana_sdk_ids::system_program::ID),
    ];
    let steps: Vec<(usize, AccountMeta, InstructionError)> = vec![
        (0, ro(stake), mismatch.clone()),
        (0, wr(stake), ia.clone()),
        (1, ro(to), mismatch.clone()),
        (1, wr(to), ia.clone()),
        (2, ro(sysvar::clock::ID), ia.clone()),
        (3, ro(sysvar::stake_history::ID), ia.clone()),
        (4, AccountMeta::new_readonly(w.pubkey(), true), InstructionError::MissingRequiredSignature),
        (5, ro(stake_program::ID), InstructionError::IncorrectProgramId),
    ];
    for (i, fix, want) in steps {
        let signers: &[&Keypair] = if v[4].is_signer { &[&w] } else { &[] };
        assert_eq!(bunker_err(f.exec(&a, &v, signers)), want, "withdraw, before fixing account {i}");
        v[i] = fix;
    }
    assert_eq!(v, withdraw_accounts(&stake, &to, &w.pubkey()));

    // AuthorizeWithdrawer: stake named and writable, then WithdrawerIsBunker, then clock,
    // withdrawer signs, stake program.
    let to_bunker = Action::AuthorizeWithdrawer { stake: stake.to_bytes(), new_withdrawer: f.bunker.to_bytes() };
    f.approve_all(&to_bunker, &[0, 1]);
    let bad = [ro(other), ro(sysvar::stake_history::ID), ro(w.pubkey()), ro(solana_sdk_ids::vote::ID)];
    assert_eq!(bunker_err(f.exec(&to_bunker, &bad, &[])), mismatch);
    let mut v = bad.to_vec();
    v[0] = ro(stake);
    assert_eq!(bunker_err(f.exec(&to_bunker, &v, &[])), ia);
    v[0] = wr(stake);
    assert_eq!(bunker_err(f.exec(&to_bunker, &v, &[])), is(BunkerError::WithdrawerIsBunker));
    let b = Action::AuthorizeWithdrawer { stake: stake.to_bytes(), new_withdrawer: [9; 32] };
    f.approve_all(&b, &[0, 1]);
    assert_eq!(bunker_err(f.exec(&b, &v, &[])), ia);
    v[1] = ro(sysvar::clock::ID);
    assert_eq!(bunker_err(f.exec(&b, &v, &[])), InstructionError::MissingRequiredSignature);
    v[2] = AccountMeta::new_readonly(w.pubkey(), true);
    assert_eq!(bunker_err(f.exec(&b, &v, &[&w])), InstructionError::IncorrectProgramId);

    // SetLockup: stake named, stake writable, then stake program.
    let c = set_lockup(&stake, Some(0), Some(0), None);
    f.approve_all(&c, &[0, 1]);
    let not_stake = ro(solana_sdk_ids::system_program::ID);
    assert_eq!(bunker_err(f.exec(&c, &[ro(other), not_stake.clone()], &[])), mismatch);
    assert_eq!(bunker_err(f.exec(&c, &[ro(stake), not_stake.clone()], &[])), ia);
    assert_eq!(bunker_err(f.exec(&c, &[wr(stake), not_stake], &[])), InstructionError::IncorrectProgramId);

    assert_eq!(f.st().pending, 1);
    assert_eq!(meta(&f.h, &stake).epoch, u64::MAX);
    assert_eq!(f.h.balance(&to), 0);
}

// ---------------------------------------------------------------- attacker suite
// The attacker holds `f.w` (withdrawer and staker of the locked stake) but no Falcon key.

#[test]
fn attacker_direct_withdraw_fails() {
    let mut f = setup();
    let (stake, w, thief) = (f.stake, f.w.insecure_clone(), Keypair::new().pubkey());
    let ix = stake_ix::withdraw(&stake, &w.pubkey(), &thief, SOL, None);
    assert_eq!(stake_err(f.h.send(&[ix], &[&w])), stake_is(StakeError::LockupInForce));
    // naming the bunker as custodian does not help: it cannot sign
    let mut ix = stake_ix::withdraw(&stake, &w.pubkey(), &thief, SOL, Some(&f.bunker));
    ix.accounts.last_mut().unwrap().is_signer = false;
    assert_eq!(stake_err(f.h.send(&[ix], &[&w])), InstructionError::MissingRequiredSignature);
    // even fully deactivated
    f.delegate_and_deactivate(&stake);
    let ix = stake_ix::withdraw(&stake, &w.pubkey(), &thief, SOL, None);
    assert_eq!(stake_err(f.h.send(&[ix], &[&w])), stake_is(StakeError::LockupInForce));
    assert_eq!(f.h.balance(&thief), 0);
}

#[test]
fn attacker_direct_authorize_withdrawer_fails() {
    let mut f = setup();
    let (stake, w, thief) = (f.stake, f.w.insecure_clone(), Keypair::new().pubkey());
    let ix = stake_ix::authorize(&stake, &w.pubkey(), &thief, StakeAuthorize::Withdrawer, None);
    assert_eq!(stake_err(f.h.send(&[ix], &[&w])), stake_is(StakeError::CustodianMissing));
    let mut ix = stake_ix::authorize(&stake, &w.pubkey(), &thief, StakeAuthorize::Withdrawer, Some(&f.bunker));
    ix.accounts.last_mut().unwrap().is_signer = false;
    assert_eq!(stake_err(f.h.send(&[ix], &[&w])), stake_is(StakeError::CustodianMissing));
    assert_eq!(meta(&f.h, &stake).withdrawer, w.pubkey());
}

#[test]
fn attacker_direct_set_lockup_fails() {
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let unlock = LockupArgs { unix_timestamp: Some(0), epoch: Some(0), custodian: Some(w.pubkey()) };
    // the withdrawer signing in the custodian slot
    let ix = stake_ix::set_lockup(&stake, &unlock, &w.pubkey());
    assert_eq!(stake_err(f.h.send(&[ix], &[&w])), InstructionError::MissingRequiredSignature);
    // the bunker in the custodian slot, not signing
    let mut ix = stake_ix::set_lockup(&stake, &unlock, &f.bunker);
    ix.accounts[1].is_signer = false;
    assert_eq!(stake_err(f.h.send(&[ix], &[])), InstructionError::MissingRequiredSignature);
    let m = meta(&f.h, &stake);
    assert_eq!((m.unix_ts, m.epoch, m.custodian), (i64::MAX, u64::MAX, f.bunker));
}

#[test]
fn attacker_authorize_checked_withdrawer_fails() {
    // AuthorizeChecked: the new authority signs too; the custodian check is the same.
    let mut f = setup();
    let (stake, w, thief) = (f.stake, f.w.insecure_clone(), Keypair::new());
    let ix = stake_ix::authorize_checked(&stake, &w.pubkey(), &thief.pubkey(), StakeAuthorize::Withdrawer, None);
    assert_eq!(stake_err(f.h.send(&[ix], &[&w, &thief])), stake_is(StakeError::CustodianMissing));
    let mut ix =
        stake_ix::authorize_checked(&stake, &w.pubkey(), &thief.pubkey(), StakeAuthorize::Withdrawer, Some(&f.bunker));
    ix.accounts.last_mut().unwrap().is_signer = false;
    assert_eq!(stake_err(f.h.send(&[ix], &[&w, &thief])), stake_is(StakeError::CustodianMissing));
    assert_eq!(meta(&f.h, &stake).withdrawer, w.pubkey());
}

#[test]
fn attacker_set_lockup_checked_fails() {
    // SetLockupChecked: while the lockup is in force only the current custodian may sign.
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let unlock = LockupArgs { unix_timestamp: Some(0), epoch: Some(0), custodian: None };
    // the withdraw key in the custodian slot
    let ix = stake_ix::set_lockup_checked(&stake, &unlock, &w.pubkey());
    assert_eq!(stake_err(f.h.send(&[ix], &[&w])), InstructionError::MissingRequiredSignature);
    // ... also when it names itself as the new custodian (which must sign, and does)
    let take = LockupArgs { unix_timestamp: None, epoch: None, custodian: Some(w.pubkey()) };
    let ix = stake_ix::set_lockup_checked(&stake, &take, &w.pubkey());
    assert_eq!(stake_err(f.h.send(&[ix], &[&w])), InstructionError::MissingRequiredSignature);
    // the bunker in the custodian slot, not signing
    let mut ix = stake_ix::set_lockup_checked(&stake, &unlock, &f.bunker);
    ix.accounts[1].is_signer = false;
    assert_eq!(stake_err(f.h.send(&[ix], &[])), InstructionError::MissingRequiredSignature);
    let m = meta(&f.h, &stake);
    assert_eq!((m.unix_ts, m.epoch, m.custodian), (i64::MAX, u64::MAX, f.bunker));
}

/// A locked stake (custodian = the bunker) whose withdraw and stake authority is the
/// seed-derived address `create_with_seed(base, SEED, OWNER)`; the attacker holds `base`.
const SEED: &str = "stake-bunker-test";
const SEED_OWNER: Pubkey = Pubkey::new_from_array([9; 32]);

fn seed_authority_stake(f: &mut Fixture, base: &Keypair) -> (Pubkey, Pubkey) {
    let derived = Pubkey::create_with_seed(&base.pubkey(), SEED, &SEED_OWNER).unwrap();
    let kp = Keypair::new();
    let auth = Authorized { staker: derived, withdrawer: derived };
    let lamports = f.reserve() + SOL;
    let ixs = stake_ix::create_account(&f.h.payer.pubkey(), &kp.pubkey(), &auth, &locked_by(f), lamports);
    f.h.send(&ixs, &[&kp]).expect("create a stake with a seed-derived authority");
    (kp.pubkey(), derived)
}

#[test]
fn attacker_authorize_with_seed_withdrawer_fails() {
    let mut f = setup();
    let base = Keypair::new();
    let (stake, derived) = seed_authority_stake(&mut f, &base);
    let thief = Keypair::new().pubkey();
    // the withdrawer needs the custodian while the lockup is in force
    let ix = stake_ix::authorize_with_seed(&stake, &base.pubkey(), SEED.into(), &SEED_OWNER, &thief, StakeAuthorize::Withdrawer, None);
    assert_eq!(stake_err(f.h.send(&[ix], &[&base])), stake_is(StakeError::CustodianMissing));
    let mut ix = stake_ix::authorize_with_seed(
        &stake,
        &base.pubkey(),
        SEED.into(),
        &SEED_OWNER,
        &thief,
        StakeAuthorize::Withdrawer,
        Some(&f.bunker),
    );
    ix.accounts.last_mut().unwrap().is_signer = false;
    // naming the bunker without its signature: the seed variants reject a non-signing custodian
    // account outright (plain Authorize ignores it and reports CustodianMissing)
    assert_eq!(stake_err(f.h.send(&[ix], &[&base])), InstructionError::MissingRequiredSignature);
    assert_eq!(meta(&f.h, &stake).withdrawer, derived);
    // the base key really is the seed authority: the staker role (no lockup check) does move
    let ix = stake_ix::authorize_with_seed(&stake, &base.pubkey(), SEED.into(), &SEED_OWNER, &thief, StakeAuthorize::Staker, None);
    f.h.send(&[ix], &[&base]).expect("staker via seed");
    assert_eq!(meta(&f.h, &stake).staker, thief);
}

#[test]
fn attacker_authorize_checked_with_seed_withdrawer_fails() {
    let mut f = setup();
    let base = Keypair::new();
    let (stake, derived) = seed_authority_stake(&mut f, &base);
    let thief = Keypair::new();
    let ix = stake_ix::authorize_checked_with_seed(
        &stake,
        &base.pubkey(),
        SEED.into(),
        &SEED_OWNER,
        &thief.pubkey(),
        StakeAuthorize::Withdrawer,
        None,
    );
    assert_eq!(stake_err(f.h.send(&[ix], &[&base, &thief])), stake_is(StakeError::CustodianMissing));
    let mut ix = stake_ix::authorize_checked_with_seed(
        &stake,
        &base.pubkey(),
        SEED.into(),
        &SEED_OWNER,
        &thief.pubkey(),
        StakeAuthorize::Withdrawer,
        Some(&f.bunker),
    );
    ix.accounts.last_mut().unwrap().is_signer = false;
    assert_eq!(stake_err(f.h.send(&[ix], &[&base, &thief])), InstructionError::MissingRequiredSignature);
    assert_eq!(meta(&f.h, &stake).withdrawer, derived);
}

#[test]
fn attacker_split_then_withdraw_fails() {
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let reserve = f.reserve();
    // the attacker is also the staker, so split is allowed; the new account inherits
    // the authorities and the lockup (custodian = bunker)
    let new = Keypair::new();
    let ixs = stake_ix::split(&stake, &w.pubkey(), reserve + SOL, &new.pubkey());
    f.h.send(&ixs, &[&w, &new]).expect("split by staker");
    let m = meta(&f.h, &new.pubkey());
    assert_eq!((m.unix_ts, m.epoch, m.custodian), (i64::MAX, u64::MAX, f.bunker));
    assert_eq!(m.withdrawer, w.pubkey());
    assert_eq!(f.h.balance(&new.pubkey()), reserve + SOL);

    let thief = Keypair::new().pubkey();
    let ix = stake_ix::withdraw(&new.pubkey(), &w.pubkey(), &thief, SOL, None);
    assert_eq!(stake_err(f.h.send(&[ix], &[&w])), stake_is(StakeError::LockupInForce));
    let all = f.h.balance(&new.pubkey());
    let ix = stake_ix::withdraw(&new.pubkey(), &w.pubkey(), &thief, all, None);
    assert_eq!(stake_err(f.h.send(&[ix], &[&w])), stake_is(StakeError::LockupInForce));
    assert_eq!(f.h.balance(&thief), 0);
}

/// A stake account the attacker creates himself with the same authorities as the victim's
/// (staker = withdrawer = the stolen key) and the given lockup.
fn attacker_stake(f: &mut Fixture, w: &Keypair, lockup: Lockup, lamports: u64) -> Pubkey {
    let kp = Keypair::new();
    let auth = Authorized { staker: w.pubkey(), withdrawer: w.pubkey() };
    let ixs = stake_ix::create_account(&f.h.payer.pubkey(), &kp.pubkey(), &auth, &lockup, lamports);
    f.h.send(&ixs, &[&kp]).expect("attacker creates a stake account");
    kp.pubkey()
}

fn locked_by(f: &Fixture) -> Lockup {
    Lockup { unix_timestamp: i64::MAX, epoch: u64::MAX, custodian: f.bunker }
}

#[test]
fn attacker_merge_cannot_shed_the_lockup() {
    // Stake program rule (metas_can_merge): authorities must be equal AND lockups equal unless
    // both have expired. The attacker holds the staker key, so merge itself is authorized.
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let reserve = f.reserve();
    let free = attacker_stake(&mut f, &w, Lockup::default(), reserve + SOL);
    let (before_locked, before_free) = (f.h.balance(&stake), f.h.balance(&free));

    // locked -> unlocked destination, and unlocked -> locked destination: both refused
    let ixs = stake_ix::merge(&free, &stake, &w.pubkey());
    assert_eq!(stake_err(f.h.send(&ixs, &[&w])), stake_is(StakeError::MergeMismatch));
    let ixs = stake_ix::merge(&stake, &free, &w.pubkey());
    assert_eq!(stake_err(f.h.send(&ixs, &[&w])), stake_is(StakeError::MergeMismatch));
    // a lockup with the attacker as custodian (not in force for him) does not match either
    let own = Lockup { unix_timestamp: i64::MAX, epoch: u64::MAX, custodian: w.pubkey() };
    let mine = attacker_stake(&mut f, &w, own, reserve + SOL);
    let ixs = stake_ix::merge(&mine, &stake, &w.pubkey());
    assert_eq!(stake_err(f.h.send(&ixs, &[&w])), stake_is(StakeError::MergeMismatch));
    assert_eq!((f.h.balance(&stake), f.h.balance(&free)), (before_locked, before_free));

    // the only merge that works is into an account with the very same lockup (custodian =
    // bunker): the funds stay locked
    let lock = locked_by(&f);
    let same = attacker_stake(&mut f, &w, lock, reserve + SOL);
    let ixs = stake_ix::merge(&same, &stake, &w.pubkey());
    f.h.send(&ixs, &[&w]).expect("merge into an identically locked account");
    let m = meta(&f.h, &same);
    assert_eq!((m.unix_ts, m.epoch, m.custodian), (i64::MAX, u64::MAX, f.bunker));
    let thief = Keypair::new().pubkey();
    let ix = stake_ix::withdraw(&same, &w.pubkey(), &thief, SOL, None);
    assert_eq!(stake_err(f.h.send(&[ix], &[&w])), stake_is(StakeError::LockupInForce));
    assert_eq!(f.h.balance(&thief), 0);
}

#[test]
fn attacker_move_lamports_to_unlocked_stake_fails() {
    // MoveLamports (SIMD-0148) runs the same authority + lockup match as merge.
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let reserve = f.reserve();
    let free = attacker_stake(&mut f, &w, Lockup::default(), reserve + SOL);
    let before = (f.h.balance(&stake), f.h.balance(&free));
    let ix = stake_ix::move_lamports(&stake, &free, &w.pubkey(), SOL);
    assert_eq!(stake_err(f.h.send(&[ix], &[&w])), stake_is(StakeError::MergeMismatch));
    assert_eq!((f.h.balance(&stake), f.h.balance(&free)), before);
    // positive control (the instruction is live here): into an identically locked account
    // it works, and the lamports stay under the bunker's lockup
    let lock = locked_by(&f);
    let same = attacker_stake(&mut f, &w, lock, reserve + SOL);
    let ix = stake_ix::move_lamports(&stake, &same, &w.pubkey(), SOL);
    f.h.send(&[ix], &[&w]).expect("move lamports between identically locked accounts");
    assert_eq!(f.h.balance(&same), reserve + 2 * SOL);
    assert_eq!(meta(&f.h, &same).custodian, f.bunker);
}

#[test]
fn attacker_move_stake_to_unlocked_stake_fails() {
    // MoveStake needs a fully active source: the attacker (staker) delegates the victim's
    // stake first, then tries to move it into his own unlocked account.
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let reserve = f.reserve();
    let vote = f.h.create_vote_account();
    f.h.delegate(&stake, &w, &vote).expect("delegate by staker");
    f.h.warp_epochs(2);
    let free = attacker_stake(&mut f, &w, Lockup::default(), reserve + SOL);
    let before = (f.h.balance(&stake), f.h.balance(&free));
    let ix = stake_ix::move_stake(&stake, &free, &w.pubkey(), SOL);
    assert_eq!(stake_err(f.h.send(&[ix], &[&w])), stake_is(StakeError::MergeMismatch));
    assert_eq!((f.h.balance(&stake), f.h.balance(&free)), before);
    let m = meta(&f.h, &stake);
    assert_eq!((m.unix_ts, m.epoch, m.custodian), (i64::MAX, u64::MAX, f.bunker));
}

#[test]
fn withdrawer_set_to_the_bunker_outside_the_program_loses_the_second_factor() {
    // SPEC I20 qualification (security review PoC): if the owner makes the bunker PDA the
    // stake's withdraw authority by other means (here: at account creation), the stake program
    // accepts the custodian's signature as the withdrawer's, so the quorum ALONE withdraws;
    // any signer can fill the "withdrawer" account slot. The program itself refuses to set this
    // up via AuthorizeWithdrawer (WithdrawerIsBunker, see execute_oneshot.rs).
    let mut f = setup();
    let staker = Keypair::new();
    let stake = Keypair::new();
    let auth = Authorized { staker: staker.pubkey(), withdrawer: f.bunker };
    let lockup = locked_by(&f);
    let lamports = f.reserve() + SOL;
    let ixs = stake_ix::create_account(&f.h.payer.pubkey(), &stake.pubkey(), &auth, &lockup, lamports);
    f.h.send(&ixs, &[&stake]).unwrap();
    let to = Pubkey::new_unique();
    let a = withdraw(&stake.pubkey(), &to, SOL);
    f.approve_all(&a, &[0, 1]);
    let anyone = Keypair::new();
    f.h.airdrop(&anyone.pubkey(), SOL);
    f.exec(&a, &withdraw_accounts(&stake.pubkey(), &to, &anyone.pubkey()), &[&anyone])
        .expect("quorum alone withdraws when the bunker is also the withdrawer");
    assert_eq!(f.h.balance(&to), SOL);
}

#[test]
fn both_factors_can_hand_the_stake_to_another_bunker() {
    // SPEC I19/I20, third path: the program refuses only its OWN address as new withdrawer.
    // With both factors (bunker A's quorum + the withdraw key) the owner can make a different
    // bunker B the withdraw authority, then (A's quorum alone) move the custodian to B; from then
    // on B's quorum alone controls the stake. Not an attack: it needs everything a withdraw needs.
    // (The CLI refuses an off-curve new withdrawer such as a bunker unless --force is given.)
    let mut f = setup();
    let stake = f.stake;
    let other = Keypair::new();
    let b_keys: Vec<FalconKey> = (0..3).map(|_| FalconKey::generate()).collect();
    let b = init_bunker(&mut f.h, &other, &b_keys, 2);
    let w = f.w.insecure_clone();
    let a = Action::AuthorizeWithdrawer { stake: stake.to_bytes(), new_withdrawer: b.to_bytes() };
    f.approve_all(&a, &[0, 1]);
    f.exec(&a, &authorize_accounts(&stake, &w.pubkey()), &[&w]).expect("A's quorum + withdraw key");
    let a = set_lockup(&stake, None, None, Some(b));
    f.approve_all(&a, &[0, 2]);
    f.exec(&a, &lockup_accounts(&stake), &[]).expect("A's quorum alone moves the custodian");
    let m = meta(&f.h, &stake);
    assert_eq!((m.withdrawer, m.custodian, m.unix_ts), (b, b, i64::MAX));
    // the old withdraw key alone can do nothing any more
    let to = Pubkey::new_unique();
    let ix = stake_ix::withdraw(&stake, &w.pubkey(), &to, SOL, None);
    assert_eq!(stake_err(f.h.send(&[ix], &[&w])), InstructionError::MissingRequiredSignature);
    // B's quorum alone withdraws: any signer fills the "withdrawer" slot
    let a = withdraw(&stake, &to, SOL);
    approve_all(&mut f.h, &b, &b_keys, &a, &[0, 1]);
    let anyone = Keypair::new();
    f.h.airdrop(&anyone.pubkey(), SOL);
    let ix = ix_execute(&PROGRAM_ID, &b, &a, &withdraw_accounts(&stake, &to, &anyone.pubkey()));
    f.h.send(&[budget(), ix], &[&anyone]).expect("B's quorum alone withdraws");
    assert_eq!(f.h.balance(&to), SOL);
}

#[test]
fn attacker_propose_with_garbage_signature_fails() {
    let mut f = setup();
    let (stake, thief) = (f.stake, Pubkey::new_unique());
    let a = withdraw(&stake, &thief, SOL);
    let mut buf = [0u8; stake_bunker_core::MAX_ENCODED_LEN];
    let n = a.encode(&mut buf);
    let hash = action_hash(&buf[..n]);
    let before = f.st();

    // random bytes, and a well-formed signature by the attacker's own Falcon key
    let mut junk = [0u8; 666];
    for (i, b) in junk.iter_mut().enumerate() {
        *b = (i * 7 + 3) as u8;
    }
    let msg = approval_message(PROGRAM_ID.as_array(), f.bunker.as_array(), before.nonce, &hash);
    let own = FalconKey::generate().sign(&msg);
    for sig in [junk, own] {
        for key_index in 0..3u8 {
            let ix = ix_propose(&PROGRAM_ID, &f.bunker, &hash, key_index, &sig);
            let r = f.h.send(&[budget(), ix], &[]);
            assert_eq!(bunker_err(r), is(BunkerError::BadSignature));
        }
    }
    assert_eq!(f.st(), before);
    assert_eq!(f.st().pending, 0);
}

#[test]
fn attacker_execute_without_approvals_fails() {
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let thief = Pubkey::new_unique();
    let a = withdraw(&stake, &thief, SOL);
    let accts = withdraw_accounts(&stake, &thief, &w.pubkey());
    // nothing proposed
    assert_eq!(bunker_err(f.exec(&a, &accts, &[&w])), is(BunkerError::NoPending));

    // a legitimate proposal with one approval (below threshold 2)
    let to = Pubkey::new_unique();
    let legit = withdraw(&stake, &to, SOL);
    f.approve_all(&legit, &[0]);
    let legit_accts = withdraw_accounts(&stake, &to, &w.pubkey());
    let r = f.exec(&legit, &legit_accts, &[&w]);
    assert_eq!(bunker_err(r), is(BunkerError::InsufficientApprovals));

    // quorum reached: the attacker still cannot redirect it to himself
    let st = f.st();
    let sig = f.keys[1].sign(&approval_message(PROGRAM_ID.as_array(), f.bunker.as_array(), st.pn, &st.hash));
    f.h.send(&[budget(), stake_bunker_cli::tx::ix_approve(&PROGRAM_ID, &f.bunker, 1, &sig)], &[])
        .expect("approve");
    assert_eq!(bunker_err(f.exec(&a, &accts, &[&w])), is(BunkerError::HashMismatch));
    let more = withdraw(&stake, &to, 2 * SOL);
    assert_eq!(bunker_err(f.exec(&more, &legit_accts, &[&w])), is(BunkerError::HashMismatch));
    assert_eq!(f.h.balance(&thief), 0);
    assert_eq!(f.h.balance(&to), 0);
    assert_eq!(f.st().pending, 1);
}

#[test]
fn attacker_own_bunker_is_not_the_custodian() {
    // the attacker sets up his own bunker (his own Falcon key, threshold 1); its PDA
    // signs the CPI but is not the stake's custodian
    let mut f = setup();
    let (stake, w) = (f.stake, f.w.insecure_clone());
    let evil_keys = vec![FalconKey::generate()];
    let evil = init_bunker(&mut f.h, &w, &evil_keys, 1);
    assert_ne!(evil, f.bunker);
    let thief = Pubkey::new_unique();
    let a = withdraw(&stake, &thief, SOL);
    approve_all(&mut f.h, &evil, &evil_keys, &a, &[0]);
    let ix = ix_execute(&PROGRAM_ID, &evil, &a, &withdraw_accounts(&stake, &thief, &w.pubkey()));
    let r = f.h.send(&[budget(), ix], &[&w]);
    assert_eq!(stake_err(r), stake_is(StakeError::LockupInForce));
    assert_eq!(f.h.balance(&thief), 0);
}

// ---------------------------------------------------------------- measurements

#[test]
fn execute_stake_cu_and_size() {
    let mut f = setup();
    let stake = f.stake;
    let w = f.w.insecure_clone();
    let measure = |f: &mut Fixture, a: &Action, accts: &[AccountMeta], signers: &[&Keypair], tag: &str| {
        let ix = ix_execute(&PROGRAM_ID, &f.bunker, a, accts);
        // built by hand, so the Lean verifier account is added here (identity under Rust)
        let msg = Message::new(&for_variant(&[budget(), ix]), Some(&f.h.payer.pubkey()));
        let mut all: Vec<&Keypair> = vec![&f.h.payer];
        all.extend_from_slice(signers);
        let tx = Transaction::new(&all, msg, f.h.svm.latest_blockhash());
        let len = 1 + tx.signatures.len() * 64 + tx.message.serialize().len();
        let meta = f.h.svm.send_transaction(tx).expect(tag);
        f.h.svm.expire_blockhash();
        assert!(len <= 1232, "{tag}: tx {len} bytes");
        println!("{tag} variant={:?} tx_bytes={len} cu={}", variant(), meta.compute_units_consumed);
    };

    let to = Pubkey::new_unique();
    let a = withdraw(&stake, &to, SOL);
    f.approve_all(&a, &[0, 1]);
    measure(&mut f, &a, &withdraw_accounts(&stake, &to, &w.pubkey()), &[&w], "EXECUTE_WITHDRAW");

    let new_w = Keypair::new();
    let a = Action::AuthorizeWithdrawer { stake: stake.to_bytes(), new_withdrawer: new_w.pubkey().to_bytes() };
    f.approve_all(&a, &[0, 1]);
    measure(&mut f, &a, &authorize_accounts(&stake, &w.pubkey()), &[&w], "EXECUTE_AUTHORIZE_WITHDRAWER");
    assert_eq!(meta(&f.h, &stake).withdrawer, new_w.pubkey());

    // largest SetLockup encoding (all three fields present)
    let a = set_lockup(&stake, Some(1), Some(2), Some(Pubkey::new_unique()));
    f.approve_all(&a, &[0, 1]);
    measure(&mut f, &a, &lockup_accounts(&stake), &[], "EXECUTE_SET_LOCKUP");
}
