mod common;

use common::{for_variant, variant, Harness, Variant, PROGRAM_ID};
use solana_instruction::{error::InstructionError, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_pubkey::Pubkey;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solana_transaction_error::TransactionError;
use stake_bunker_cli::{
    falcon_keys::FalconKey,
    tx::{bunker_pda, ix_add_key, ix_approve, ix_finalize, ix_init, ix_propose},
};
use stake_bunker_core::approval_message;
use stake_bunker_program::{state::Bunker, BunkerError};

const ID: [u8; 32] = [42; 32];

struct Fixture {
    h: Harness,
    keys: [FalconKey; 3],
    bunker: Pubkey,
}

fn budget() -> Instruction {
    // ComputeBudgetInstruction::SetComputeUnitLimit(400_000)
    let mut data = vec![2u8];
    data.extend_from_slice(&400_000u32.to_le_bytes());
    Instruction { program_id: solana_sdk_ids::compute_budget::ID, accounts: vec![], data }
}

fn setup(finalize: bool) -> Fixture {
    let mut h = Harness::new();
    let me = Keypair::new();
    let keys = [FalconKey::generate(), FalconKey::generate(), FalconKey::generate()];
    h.send(&[ix_init(&PROGRAM_ID, &h.payer.pubkey(), &me.pubkey(), &ID, 2, 3)], &[&me]).unwrap();
    for (i, k) in keys.iter().enumerate() {
        h.send(&[ix_add_key(&PROGRAM_ID, &me.pubkey(), &ID, i as u8, &k.pk)], &[&me]).unwrap();
    }
    if finalize {
        h.send(&[ix_finalize(&PROGRAM_ID, &me.pubkey(), &ID)], &[&me]).unwrap();
    }
    let bunker = bunker_pda(&PROGRAM_ID, &me.pubkey(), &ID).0;
    Fixture { h, keys, bunker }
}

fn hash(n: u8) -> [u8; 32] {
    [n; 32]
}

impl Fixture {
    fn msg(&self, nonce: u64, action: &[u8; 32]) -> [u8; 119] {
        approval_message(PROGRAM_ID.as_array(), self.bunker.as_array(), nonce, action)
    }

    fn state(&self) -> Bunker2 {
        let d = self.h.svm.get_account(&self.bunker).unwrap().data;
        let b = Bunker::from_bytes(&d).unwrap();
        Bunker2 { pending: b.pending, approvals: b.approvals, hash: b.pending_hash, nonce: b.nonce(), pn: b.proposal_nonce() }
    }

    fn propose_with(&mut self, action: [u8; 32], idx: u8, sig: &[u8; 666]) -> litesvm::types::TransactionResult {
        let ix = ix_propose(&PROGRAM_ID, &self.bunker, &action, idx, sig);
        self.h.send(&[budget(), ix], &[])
    }

    fn propose(&mut self, action: [u8; 32], idx: u8) -> litesvm::types::TransactionResult {
        let n = self.state().nonce;
        let sig = self.keys[idx as usize].sign(&self.msg(n, &action));
        self.propose_with(action, idx, &sig)
    }

    fn approve_with(&mut self, idx: u8, sig: &[u8; 666]) -> litesvm::types::TransactionResult {
        let ix = ix_approve(&PROGRAM_ID, &self.bunker, idx, sig);
        self.h.send(&[budget(), ix], &[])
    }

    fn approve(&mut self, idx: u8) -> litesvm::types::TransactionResult {
        let st = self.state();
        let sig = self.keys[idx as usize].sign(&self.msg(st.pn, &st.hash));
        self.approve_with(idx, &sig)
    }
}

impl Fixture {
    /// Propose + approve + execute SetThreshold(2) (the current threshold: a no-op that only
    /// consumes the nonce, which is how a quorum cancels outstanding signatures).
    fn execute_noop_at_quorum(&mut self) {
        let a = stake_bunker_core::Action::SetThreshold { threshold: 2 };
        let mut buf = [0u8; stake_bunker_core::MAX_ENCODED_LEN];
        let n = a.encode(&mut buf);
        let h = stake_bunker_core::action_hash(&buf[..n]);
        self.propose(h, 0).unwrap();
        self.approve(1).unwrap();
        let ix = stake_bunker_cli::tx::ix_execute(&PROGRAM_ID, &self.bunker, &a, &[]);
        self.h.send(&[budget(), ix], &[]).expect("execute no-op");
    }
}

#[derive(Debug)]
struct Bunker2 {
    pending: u8,
    approvals: u8,
    hash: [u8; 32],
    nonce: u64,
    pn: u64,
}

fn code(res: litesvm::types::TransactionResult) -> InstructionError {
    match res.expect_err("expected failure").err {
        TransactionError::InstructionError(_, e) => e,
        other => panic!("unexpected tx error: {other:?}"),
    }
}

fn is(e: BunkerError) -> InstructionError {
    InstructionError::Custom(e as u32)
}

#[test]
fn propose_sets_pending_and_first_approval() {
    let mut f = setup(true);
    f.propose(hash(1), 1).expect("propose");
    let s = f.state();
    assert_eq!((s.pending, s.approvals, s.hash), (1, 0b010, hash(1)));
}

#[test]
fn approve_second_key_sets_bit() {
    let mut f = setup(true);
    f.propose(hash(1), 0).unwrap();
    f.approve(2).expect("approve");
    let s = f.state();
    assert_eq!((s.pending, s.approvals, s.hash), (1, 0b101, hash(1)));
}

#[test]
fn approve_same_key_twice_fails() {
    let mut f = setup(true);
    f.propose(hash(1), 0).unwrap();
    f.approve(1).unwrap();
    assert_eq!(code(f.approve(1)), is(BunkerError::AlreadyApproved));
    // the proposer cannot re-approve either
    assert_eq!(code(f.approve(0)), is(BunkerError::AlreadyApproved));
    assert_eq!(f.state().approvals, 0b011);
}

#[test]
fn approve_with_wrong_key_index_sig_fails() {
    let mut f = setup(true);
    f.propose(hash(1), 0).unwrap();
    // key 2 signs correctly but claims slot 1
    let sig = f.keys[2].sign(&f.msg(0, &hash(1)));
    assert_eq!(code(f.approve_with(1, &sig)), is(BunkerError::BadSignature));
    assert_eq!(f.state().approvals, 0b001);
}

#[test]
fn approve_without_pending_fails() {
    let mut f = setup(true);
    let sig = f.keys[1].sign(&f.msg(0, &hash(0)));
    assert_eq!(code(f.approve_with(1, &sig)), is(BunkerError::NoPending));
}

#[test]
fn signature_over_old_nonce_rejected() {
    let mut f = setup(true);
    // signatures are made at the current nonce (0); a future nonce is no good
    let future = f.keys[1].sign(&f.msg(1, &hash(2)));
    assert_eq!(code(f.propose_with(hash(2), 1, &future)), is(BunkerError::BadSignature));
    f.propose(hash(1), 0).unwrap();
    let future = f.keys[1].sign(&f.msg(1, &hash(1)));
    assert_eq!(code(f.approve_with(1, &future)), is(BunkerError::BadSignature));
    // an execution moves the nonce to 1; nonce-0 signatures are then old
    let old_a = f.keys[1].sign(&f.msg(0, &hash(1)));
    let old_b = f.keys[2].sign(&f.msg(0, &hash(2)));
    f.execute_noop_at_quorum();
    assert_eq!(f.state().nonce, 1);
    assert_eq!(code(f.propose_with(hash(2), 2, &old_b)), is(BunkerError::BadSignature));
    f.propose(hash(1), 0).unwrap();
    assert_eq!(code(f.approve_with(1, &old_a)), is(BunkerError::BadSignature));
    let good = f.keys[1].sign(&f.msg(1, &hash(1)));
    f.approve_with(1, &good).expect("approve at the current nonce");
}

#[test]
fn propose_and_approve_do_not_move_the_nonce() {
    // SPEC I5: only executions move the nonce
    let mut f = setup(true);
    assert_eq!((f.state().nonce, f.state().pn), (0, 0));
    f.propose(hash(1), 0).unwrap();
    assert_eq!((f.state().nonce, f.state().pn), (0, 0));
    f.propose(hash(2), 1).unwrap();
    f.approve(2).unwrap();
    assert_eq!((f.state().nonce, f.state().pn), (0, 0));
    // a failed propose changes nothing
    let bad = f.keys[0].sign(&f.msg(5, &hash(3)));
    let before = f.state();
    assert_eq!(code(f.propose_with(hash(3), 0, &bad)), is(BunkerError::BadSignature));
    assert_eq!(format!("{:?}", f.state()), format!("{before:?}"));
    // an execution moves it by exactly one
    f.execute_noop_at_quorum();
    assert_eq!((f.state().nonce, f.state().pending), (1, 0));
}

#[test]
fn replayed_propose_sig_rejected() {
    let mut f = setup(true);
    let sig = f.keys[0].sign(&f.msg(0, &hash(1)));
    f.propose_with(hash(1), 0, &sig).unwrap();
    // the very same instruction again: that approval is already counted
    assert_eq!(code(f.propose_with(hash(1), 0, &sig)), is(BunkerError::AlreadyApproved));
    assert_eq!(f.state().approvals, 0b001);
    // after an execution it is dead
    f.execute_noop_at_quorum();
    assert_eq!(code(f.propose_with(hash(1), 0, &sig)), is(BunkerError::BadSignature));
}

#[test]
fn signatures_are_role_less_approvals() {
    // SPEC I6: a signature approves (nonce, action_hash); it has no Propose/Approve role.
    // k1's signature works as an Approve or as a same-hash Propose, with the same effect.
    let mut f = setup(true);
    f.propose(hash(1), 0).unwrap();
    let k1 = f.keys[1].sign(&f.msg(0, &hash(1)));
    f.propose_with(hash(1), 1, &k1).expect("same-hash Propose adds k1's approval");
    assert_eq!(f.state().approvals, 0b011);
    assert_eq!(code(f.approve_with(1, &k1)), is(BunkerError::AlreadyApproved));
    // the approval is for that hash only: on another pending hash it does not verify
    f.propose(hash(2), 2).unwrap();
    assert_eq!(code(f.approve_with(1, &k1)), is(BunkerError::BadSignature));
    assert_eq!(f.state().approvals, 0b100);
}

#[test]
fn same_hash_propose_by_a_second_key_adds_an_approval() {
    let mut f = setup(true);
    f.propose(hash(1), 0).unwrap();
    f.propose(hash(1), 2).expect("second key, same hash");
    let s = f.state();
    assert_eq!((s.pending, s.approvals, s.hash, s.nonce), (1, 0b101, hash(1), 0));
    // and the proposer cannot count twice that way
    assert_eq!(code(f.propose(hash(1), 0)), is(BunkerError::AlreadyApproved));
}

#[test]
fn replaced_proposal_can_be_revived_at_the_same_nonce() {
    // Documented consequence of the execution nonce: until something executes, the
    // signatures for a replaced proposal stay valid, so anyone holding them can put it back.
    // Cancelling a proposal therefore needs a quorum execution (e.g. SetThreshold(current)).
    let mut f = setup(true);
    let a = hash(1);
    let b = hash(2);
    let k0_a = f.keys[0].sign(&f.msg(0, &a));
    f.propose_with(a, 0, &k0_a).unwrap();
    let k1_a = f.keys[1].sign(&f.msg(0, &a));
    f.approve_with(1, &k1_a).unwrap();
    f.propose(b, 2).unwrap();
    assert_eq!((f.state().hash, f.state().approvals), (b, 0b100));
    // a keyless third party re-lands k0's and k1's signatures for A
    f.propose_with(a, 0, &k0_a).expect("revive A");
    f.propose_with(a, 1, &k1_a).expect("k1's approval of A again");
    let s = f.state();
    assert_eq!((s.pending, s.hash, s.approvals, s.nonce), (1, a, 0b011, 0));
    // after an execution, none of them work any more
    f.execute_noop_at_quorum();
    assert_eq!(code(f.propose_with(a, 0, &k0_a)), is(BunkerError::BadSignature));
}

#[test]
fn signature_bound_to_action_hash_and_bunker() {
    let mut f = setup(true);
    // signed over hash 1 but proposing hash 2
    let sig = f.keys[0].sign(&f.msg(0, &hash(1)));
    assert_eq!(code(f.propose_with(hash(2), 0, &sig)), is(BunkerError::BadSignature));
    // signed for a different bunker address
    let other = Pubkey::new_unique();
    let m = approval_message(PROGRAM_ID.as_array(), other.as_array(), 0, &hash(1));
    let sig = f.keys[0].sign(&m);
    assert_eq!(code(f.propose_with(hash(1), 0, &sig)), is(BunkerError::BadSignature));
    // signed for a different program id
    let m = approval_message(Pubkey::new_unique().as_array(), f.bunker.as_array(), 0, &hash(1));
    let sig = f.keys[0].sign(&m);
    assert_eq!(code(f.propose_with(hash(1), 0, &sig)), is(BunkerError::BadSignature));
    assert_eq!(f.state().pending, 0);
}

#[test]
fn replaced_proposal_resets_approvals() {
    let mut f = setup(true);
    f.propose(hash(1), 0).unwrap();
    // k1's signature over A, captured before the replacement
    let stale = f.keys[1].sign(&f.msg(0, &hash(1)));
    f.approve(1).unwrap();
    assert_eq!(f.state().approvals, 0b011);
    f.propose(hash(2), 2).unwrap();
    let s = f.state();
    assert_eq!((s.pending, s.approvals, s.hash), (1, 0b100, hash(2)));
    assert_eq!(code(f.approve_with(1, &stale)), is(BunkerError::BadSignature));
    assert_eq!(f.state().approvals, 0b100);
}

#[test]
fn propose_requires_finalized_and_valid_index() {
    let mut f = setup(false);
    assert_eq!(code(f.propose(hash(1), 0)), is(BunkerError::NotFinalized));
    let sig = f.keys[0].sign(&f.msg(0, &hash(1)));
    assert_eq!(code(f.approve_with(0, &sig)), is(BunkerError::NotFinalized));

    let mut f = setup(true);
    let sig = f.keys[0].sign(&f.msg(0, &hash(1)));
    assert_eq!(code(f.propose_with(hash(1), 3, &sig)), is(BunkerError::KeyIndexOutOfRange));
    f.propose(hash(1), 0).unwrap();
    assert_eq!(code(f.approve_with(200, &sig)), is(BunkerError::KeyIndexOutOfRange));
}

#[test]
fn rejects_wrong_owner_and_readonly() {
    let mut f = setup(true);
    let sig = f.keys[0].sign(&f.msg(0, &hash(1)));
    // read-only bunker account
    let mut ix = ix_propose(&PROGRAM_ID, &f.bunker, &hash(1), 0, &sig);
    ix.accounts[0].is_writable = false;
    assert_eq!(code(f.h.send(&[budget(), ix], &[])), InstructionError::InvalidArgument);
    // an account not owned by the program
    let ix = ix_propose(&PROGRAM_ID, &Pubkey::new_unique(), &hash(1), 0, &sig);
    let e = code(f.h.send(&[budget(), ix], &[]));
    assert!(matches!(e, InstructionError::IllegalOwner | InstructionError::InvalidAccountData | InstructionError::MissingAccount), "{e:?}");
}

#[test]
fn approve_leaves_nonces_alone() {
    // SPEC I5: only executions move `nonce`; Approve moves neither nonce
    let mut f = setup(true);
    f.propose(hash(1), 0).unwrap();
    let before = f.state();
    f.approve(1).unwrap();
    let after = f.state();
    assert_eq!((after.nonce, after.pn), (before.nonce, before.pn));
    assert_eq!((after.nonce, after.pn), (0, 0));
}

#[test]
fn forged_copy_of_a_bunker_is_rejected() {
    // SPEC I12: a program-owned account at another address holding valid bunker bytes is
    // refused (the stored seeds must derive the account's own address), even with a
    // signature made for that address
    let mut f = setup(true);
    let copy = Pubkey::new_unique();
    let mut acct = f.h.svm.get_account(&f.bunker).unwrap();
    acct.lamports = 10_000_000_000;
    f.h.svm.set_account(copy, acct).unwrap();
    let m = approval_message(PROGRAM_ID.as_array(), copy.as_array(), 0, &hash(1));
    let sig = f.keys[0].sign(&m);
    let ix = ix_propose(&PROGRAM_ID, &copy, &hash(1), 0, &sig);
    assert_eq!(code(f.h.send(&[budget(), ix], &[])), is(BunkerError::AccountMismatch));
    assert_eq!(f.h.svm.get_account(&copy).unwrap().data, f.h.svm.get_account(&f.bunker).unwrap().data);
}

#[test]
fn all_signature_lengths_verify() {
    let mut f = setup(true);
    let mut lens = std::collections::BTreeSet::new();
    for i in 0..200u32 {
        let mut action = [0u8; 32];
        action[..4].copy_from_slice(&i.to_le_bytes());
        let n = f.state().nonce;
        let m = f.msg(n, &action);
        let s0 = f.keys[0].sign(&m);
        let s1 = f.keys[1].sign(&m);
        for s in [&s0, &s1] {
            let used = s.iter().rposition(|b| *b != 0).unwrap() + 1;
            lens.insert(used);
        }
        f.propose_with(action, 0, &s0).unwrap_or_else(|e| panic!("propose #{i}: {e:?}"));
        f.approve_with(1, &s1).unwrap_or_else(|e| panic!("approve #{i}: {e:?}"));
        assert_eq!(f.state().approvals, 0b011);
    }
    println!("distinct signature lengths seen: {} (min {}, max {})", lens.len(), lens.first().unwrap(), lens.last().unwrap());
    assert!(lens.len() > 1, "expected variable-length signatures");
}

#[test]
fn approve_tx_size_and_cu() {
    let mut f = setup(true);
    f.propose(hash(1), 0).unwrap();
    let sig = f.keys[1].sign(&f.msg(0, &hash(1)));
    let ix = ix_approve(&PROGRAM_ID, &f.bunker, 1, &sig);
    let msg = Message::new(&for_variant(&[budget(), ix]), Some(&f.h.payer.pubkey()));
    let tx = Transaction::new(&[&f.h.payer], msg, f.h.svm.latest_blockhash());
    let size = bincode_len(&tx);
    assert!(size <= 1232, "approve tx is {size} bytes");
    let meta = f.h.svm.send_transaction(tx).expect("approve");
    let approve_cu = meta.compute_units_consumed;

    // propose, for the report
    let mut g = setup(true);
    let sig = g.keys[0].sign(&g.msg(0, &hash(1)));
    let ix = ix_propose(&PROGRAM_ID, &g.bunker, &hash(1), 0, &sig);
    let msg = Message::new(&for_variant(&[budget(), ix]), Some(&g.h.payer.pubkey()));
    let tx = Transaction::new(&[&g.h.payer], msg, g.h.svm.latest_blockhash());
    let psize = bincode_len(&tx);
    let pcu = g.h.svm.send_transaction(tx).expect("propose").compute_units_consumed;

    let line = format!("approve: {approve_cu} CU, tx {size} B\npropose: {pcu} CU, tx {psize} B\n");
    println!("{line}");
    let target = std::env::var("CARGO_TARGET_DIR")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|_| std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../target"));
    std::fs::create_dir_all(&target).unwrap();
    // one file per variant, so a Lean run never overwrites the Rust numbers
    let file = match variant() {
        Variant::Rust => "cu-rust.txt",
        Variant::Lean => "cu-lean.txt",
    };
    std::fs::write(target.join(file), line).unwrap();
}

fn bincode_len(tx: &Transaction) -> usize {
    // legacy tx wire format: compact-u16 sig count + sigs + message
    let sigs = tx.signatures.len();
    1 + sigs * 64 + tx.message.serialize().len()
}
