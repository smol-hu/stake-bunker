#![allow(dead_code)]

pub mod stake;

use litesvm::{types::TransactionResult, LiteSVM};
use solana_clock::Clock;
use solana_epoch_schedule::EpochSchedule;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_message::Message;
use solana_pubkey::Pubkey;
use solana_signer::Signer;
use solana_stake_interface::{
    instruction as stake_ix,
    state::{Authorized, Lockup, StakeStateV2},
};
use solana_transaction::Transaction;
use solana_vote_interface::state::{VoteStateV3, VoteStateVersions};
use stake_bunker_cli::tx::{with_verifier, LEAN_VERIFIER_ID};

/// Placeholder id for our program until the real one is declared.
pub const PROGRAM_ID: Pubkey = Pubkey::new_from_array([7u8; 32]);

/// Which bunker binary the tests run against: `BUNKER_VARIANT=lean` selects the Lean build
/// (`lean_bunker.so`, which calls `falcon-verify` over CPI); unset or `rust`, the Rust one.
/// Any other value panics, so a typo never silently tests the wrong binary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Variant {
    Rust,
    Lean,
}

pub fn variant() -> Variant {
    match std::env::var("BUNKER_VARIANT") {
        Err(std::env::VarError::NotPresent) => Variant::Rust,
        Ok(v) if v == "rust" => Variant::Rust,
        Ok(v) if v == "lean" => Variant::Lean,
        other => panic!("BUNKER_VARIANT must be unset, `rust` or `lean`; got {other:?}"),
    }
}

/// Path of `$CARGO_TARGET_DIR/deploy/<file>` (default target dir: the workspace `target/`).
pub fn deploy_path(file: &str) -> std::path::PathBuf {
    let target = std::env::var("CARGO_TARGET_DIR")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|_| std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../target"));
    target.join("deploy").join(file)
}

/// Load `deploy/<file>` at `id`; panics with the build command if it is missing.
pub fn load_program(svm: &mut LiteSVM, id: Pubkey, file: &str, build: &str) {
    let so = deploy_path(file);
    if !so.exists() {
        panic!(
            "program binary not found at {}; build it first, from the repository root, with: {build}",
            so.display()
        );
    }
    svm.add_program_from_file(id, &so).unwrap_or_else(|e| panic!("load {file}: {e:?}"));
}

pub struct Harness {
    pub svm: LiteSVM,
    pub payer: Keypair,
}

impl Harness {
    /// LiteSVM with the (core BPF) stake program and our program loaded (panics if the .so
    /// is not built). Lean variant: `lean_bunker.so` at `PROGRAM_ID` plus `falcon_verify.so`
    /// at `LEAN_VERIFIER_ID`.
    pub fn new() -> Harness {
        let mut svm = LiteSVM::new().with_default_programs();
        match variant() {
            Variant::Rust => load_program(
                &mut svm,
                PROGRAM_ID,
                "stake_bunker_program.so",
                "cargo build-sbf --manifest-path program/Cargo.toml",
            ),
            Variant::Lean => {
                load_program(
                    &mut svm,
                    PROGRAM_ID,
                    "lean_bunker.so",
                    "scripts/w bash scripts/build-lean.sh LeanBunker.Entrypoint LeanBunker.Entrypoint.entrypoint lean_bunker",
                );
                load_program(
                    &mut svm,
                    LEAN_VERIFIER_ID,
                    "falcon_verify.so",
                    "cargo build-sbf --manifest-path verifier/Cargo.toml",
                );
            }
        }
        let payer = Keypair::new();
        svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
        Harness { svm, payer }
    }

    /// Send `ixs` with the harness payer plus `signers`. Lean variant: the verifier account
    /// is inserted into every bunker instruction (`with_verifier`).
    pub fn send(&mut self, ixs: &[Instruction], signers: &[&Keypair]) -> TransactionResult {
        let ixs = for_variant(ixs);
        self.send_raw(&ixs, signers)
    }

    /// `send` without the Lean account rewrite: the instructions go out exactly as given.
    pub fn send_raw(&mut self, ixs: &[Instruction], signers: &[&Keypair]) -> TransactionResult {
        let mut all: Vec<&Keypair> = vec![&self.payer];
        all.extend_from_slice(signers);
        let msg = Message::new(ixs, Some(&self.payer.pubkey()));
        let tx = Transaction::new(&all, msg, self.svm.latest_blockhash());
        let res = self.svm.send_transaction(tx);
        self.svm.expire_blockhash();
        res
    }

    pub fn airdrop(&mut self, to: &Pubkey, lamports: u64) {
        self.svm.airdrop(to, lamports).unwrap();
    }

    pub fn balance(&self, a: &Pubkey) -> u64 {
        self.svm.get_balance(a).unwrap_or(0)
    }

    /// Stake account (initialized, undelegated) with staker = withdrawer = `withdrawer`,
    /// lockup = (i64::MAX, u64::MAX, custodian). `lamports` is the total balance
    /// (must cover the rent-exempt reserve).
    pub fn create_locked_stake(
        &mut self,
        withdrawer: &Keypair,
        custodian: Pubkey,
        lamports: u64,
    ) -> Pubkey {
        let stake = Keypair::new();
        let auth = Authorized {
            staker: withdrawer.pubkey(),
            withdrawer: withdrawer.pubkey(),
        };
        let lockup = Lockup {
            unix_timestamp: i64::MAX,
            epoch: u64::MAX,
            custodian,
        };
        let ixs = stake_ix::create_account(&self.payer.pubkey(), &stake.pubkey(), &auth, &lockup, lamports);
        self.send(&ixs, &[&stake]).expect("create locked stake");
        stake.pubkey()
    }

    pub fn rent_reserve(&self) -> u64 {
        self.svm
            .minimum_balance_for_rent_exemption(StakeStateV2::size_of())
    }

    /// Install a minimal vote account (V3 state, owned by the vote program) and return its address.
    pub fn create_vote_account(&mut self) -> Pubkey {
        let vote = Keypair::new().pubkey();
        let mut data = vec![0u8; VoteStateV3::size_of()];
        let state = VoteStateV3 {
            node_pubkey: Pubkey::new_unique(),
            ..VoteStateV3::default()
        };
        VoteStateV3::serialize(&VoteStateVersions::new_v3(state), &mut data).unwrap();
        let acct = solana_account::Account {
            lamports: self.svm.minimum_balance_for_rent_exemption(data.len()),
            data,
            owner: solana_sdk_ids::vote::ID,
            executable: false,
            rent_epoch: 0,
        };
        self.svm.set_account(vote, acct).unwrap();
        vote
    }

    pub fn delegate(&mut self, stake: &Pubkey, staker: &Keypair, vote: &Pubkey) -> TransactionResult {
        let ix = stake_ix::delegate_stake(stake, &staker.pubkey(), vote);
        self.send(&[ix], &[staker])
    }

    pub fn deactivate(&mut self, stake: &Pubkey, staker: &Keypair) -> TransactionResult {
        let ix = stake_ix::deactivate_stake(stake, &staker.pubkey());
        self.send(&[ix], &[staker])
    }

    /// Jump the clock forward by `n` epochs (slot and epoch kept consistent).
    ///
    /// Limits: the StakeHistory sysvar stays empty, so warmup/cooldown completes
    /// instantly rather than following the real activation schedule, and
    /// `epoch_start_timestamp` / `unix_timestamp` are not changed.
    pub fn warp_epochs(&mut self, n: u64) {
        let mut clock: Clock = self.svm.get_sysvar();
        let schedule = self.svm.get_sysvar::<EpochSchedule>();
        clock.epoch += n;
        clock.slot = clock.slot.max(schedule.get_first_slot_in_epoch(clock.epoch));
        self.svm.set_sysvar(&clock);
    }
}

/// `ixs` as the selected variant expects them: under Lean, every instruction to `PROGRAM_ID`
/// gets the verifier account (`with_verifier`); otherwise unchanged. For tests that build and
/// send a transaction themselves (size and CU measurements).
pub fn for_variant(ixs: &[Instruction]) -> Vec<Instruction> {
    let lean = variant() == Variant::Lean;
    ixs.iter()
        .cloned()
        .map(|ix| if lean && ix.program_id == PROGRAM_ID { with_verifier(ix, &LEAN_VERIFIER_ID) } else { ix })
        .collect()
}

/// ComputeBudget SetComputeUnitLimit(400_000), for txs that verify a Falcon signature.
pub fn budget() -> Instruction {
    let mut data = vec![2u8];
    data.extend_from_slice(&400_000u32.to_le_bytes());
    Instruction { program_id: solana_sdk_ids::compute_budget::ID, accounts: vec![], data }
}

/// Propose `action` with `keys[idxs[0]]` and approve it with the rest of `idxs`
/// (each a separate tx). Returns the proposed action hash.
pub fn approve_all(
    h: &mut Harness,
    bunker: &Pubkey,
    keys: &[stake_bunker_cli::falcon_keys::FalconKey],
    action: &stake_bunker_core::Action,
    idxs: &[usize],
) -> [u8; 32] {
    use stake_bunker_core::{action_hash, MAX_ENCODED_LEN};
    let mut buf = [0u8; MAX_ENCODED_LEN];
    let n = action.encode(&mut buf);
    let hash = action_hash(&buf[..n]);
    approve_hash(h, bunker, keys, &hash, idxs);
    hash
}

/// Propose the action hash `hash` and approve it (see `approve_all`); lets tests
/// propose bytes that are not a valid encoded `Action`.
pub fn approve_hash(
    h: &mut Harness,
    bunker: &Pubkey,
    keys: &[stake_bunker_cli::falcon_keys::FalconKey],
    hash: &[u8; 32],
    idxs: &[usize],
) {
    use stake_bunker_cli::tx::{ix_approve, ix_propose};
    use stake_bunker_core::approval_message;
    let msg = |nonce: u64| approval_message(PROGRAM_ID.as_array(), bunker.as_array(), nonce, hash);
    let state = |h: &Harness| {
        let d = h.svm.get_account(bunker).unwrap().data;
        let b = stake_bunker_program::state::Bunker::from_bytes(&d).unwrap();
        (b.nonce(), b.pending == 1 && b.pending_hash == *hash, b.approvals)
    };
    // Every signature is at the current nonce. The first key proposes (replacing any other
    // pending proposal); the rest approve. Keys whose approval of this same pending hash is
    // already counted are skipped, so calling this again for a pending hash is harmless.
    for (j, &i) in idxs.iter().enumerate() {
        let (n, same, approvals) = state(h);
        if same && approvals & (1 << i) != 0 {
            continue;
        }
        let sig = keys[i].sign(&msg(n));
        if j == 0 || !same {
            h.send(&[budget(), ix_propose(&PROGRAM_ID, bunker, hash, i as u8, &sig)], &[]).expect("propose");
        } else {
            h.send(&[budget(), ix_approve(&PROGRAM_ID, bunker, i as u8, &sig)], &[]).expect("approve");
        }
    }
}

impl Harness {
    /// Send `ixs` as ONE v1 transaction (SIMD-0385, limit 4096 bytes) signed by the payer
    /// plus `signers`, with the compute-unit limit in the v1 config (no ComputeBudget
    /// instruction). Returns the result and the serialized transaction size in bytes.
    /// Lean variant: bunker instructions get the verifier account, as in `send`.
    pub fn send_v1(
        &mut self,
        ixs: &[Instruction],
        signers: &[&Keypair],
        cu_limit: u32,
    ) -> (TransactionResult, usize) {
        let ixs = for_variant(ixs);
        self.send_v1_raw(&ixs, signers, cu_limit)
    }

    /// `send_v1` without the Lean account rewrite: the instructions go out exactly as given.
    pub fn send_v1_raw(
        &mut self,
        ixs: &[Instruction],
        signers: &[&Keypair],
        cu_limit: u32,
    ) -> (TransactionResult, usize) {
        use solana_message::{v1, VersionedMessage};
        use solana_transaction::versioned::VersionedTransaction;
        let mut all: Vec<&Keypair> = vec![&self.payer];
        all.extend_from_slice(signers);
        let msg = v1::Message::try_compile_with_config(
            &self.payer.pubkey(),
            ixs,
            self.svm.latest_blockhash(),
            v1::TransactionConfig::empty()
                .with_compute_unit_limit(cu_limit)
                // v1 has no default: 0 would reject every tx (legacy default is 64 MiB)
                .with_loaded_accounts_data_size_limit(64 * 1024 * 1024),
        )
        .expect("compile v1 message");
        // v1: message, then the signatures as a fixed array (no length prefix)
        let size = msg.serialize().len() + 64 * all.len();
        let tx = VersionedTransaction::try_new(VersionedMessage::V1(msg), &all).expect("sign v1");
        assert!(matches!(tx.message, VersionedMessage::V1(_)));
        let res = self.svm.send_transaction(tx);
        self.svm.expire_blockhash();
        (res, size)
    }
}
