mod common;

use common::{approve_all, budget, for_variant, variant, Harness, PROGRAM_ID};
use solana_instruction::{error::InstructionError, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_pubkey::Pubkey;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solana_transaction_error::TransactionError;
use stake_bunker_cli::{
    falcon_keys::FalconKey,
    tx::{bunker_pda, ix_add_key, ix_approve, ix_execute, ix_finalize, ix_init, ix_propose},
};
use stake_bunker_core::{approval_message, Action};
use stake_bunker_program::{state::Bunker, BunkerError};

const ID: [u8; 32] = [42; 32];

struct Fixture {
    h: Harness,
    keys: Vec<FalconKey>,
    bunker: Pubkey,
}

fn setup() -> Fixture {
    let mut h = Harness::new();
    let me = Keypair::new();
    let keys: Vec<FalconKey> = (0..3).map(|_| FalconKey::generate()).collect();
    h.send(&[ix_init(&PROGRAM_ID, &h.payer.pubkey(), &me.pubkey(), &ID, 2, 3)], &[&me]).unwrap();
    for (i, k) in keys.iter().enumerate() {
        h.send(&[ix_add_key(&PROGRAM_ID, &me.pubkey(), &ID, i as u8, &k.pk)], &[&me]).unwrap();
    }
    h.send(&[ix_finalize(&PROGRAM_ID, &me.pubkey(), &ID)], &[&me]).unwrap();
    let bunker = bunker_pda(&PROGRAM_ID, &me.pubkey(), &ID).0;
    Fixture { h, keys, bunker }
}

#[derive(Debug, PartialEq)]
struct St {
    threshold: u8,
    pending: u8,
    approvals: u8,
    nonce: u64,
    pn: u64,
    key1: Vec<u8>,
}

impl Fixture {
    fn st(&self) -> St {
        let d = self.h.svm.get_account(&self.bunker).unwrap().data;
        let b = Bunker::from_bytes(&d).unwrap();
        St {
            threshold: b.threshold,
            pending: b.pending,
            approvals: b.approvals,
            nonce: b.nonce(),
            pn: b.proposal_nonce(),
            key1: b.keys[1].to_vec(),
        }
    }
    fn msg(&self, nonce: u64, hash: &[u8; 32]) -> [u8; 119] {
        approval_message(PROGRAM_ID.as_array(), self.bunker.as_array(), nonce, hash)
    }
    fn approve_all(&mut self, a: &Action, idxs: &[usize]) -> [u8; 32] {
        approve_all(&mut self.h, &self.bunker, &self.keys, a, idxs)
    }
    fn exec(&mut self, a: &Action) -> litesvm::types::TransactionResult {
        let ix = ix_execute(&PROGRAM_ID, &self.bunker, a, &[]);
        self.h.send(&[budget(), ix], &[])
    }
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

fn set_t(t: u8) -> Action {
    Action::SetThreshold { threshold: t }
}

fn replace(index: u8, pk: &[u8; 897]) -> Action {
    Action::ReplaceKey { index, raw_pk: *pk }
}

#[test]
fn execute_below_threshold_fails() {
    let mut f = setup();
    let a = set_t(3);
    f.approve_all(&a, &[0]);
    assert_eq!(code(f.exec(&a)), is(BunkerError::InsufficientApprovals));
    assert_eq!(f.st().threshold, 2);
}

#[test]
fn execute_without_pending_fails() {
    let mut f = setup();
    assert_eq!(code(f.exec(&set_t(3))), is(BunkerError::NoPending));
}

#[test]
fn execute_with_different_bytes_fails() {
    let mut f = setup();
    f.approve_all(&set_t(3), &[0, 1]);
    assert_eq!(code(f.exec(&set_t(1))), is(BunkerError::HashMismatch));
    assert_eq!(f.st().threshold, 2);
}

#[test]
fn execute_garbage_bytes_with_matching_hash_is_invalid_data() {
    let mut f = setup();
    // Propose the hash of undecodable bytes (tag 9); approvals reach quorum.
    let bytes = [9u8, 1, 2];
    let hash = stake_bunker_core::action_hash(&bytes);
    let sig = f.keys[0].sign(&f.msg(0, &hash));
    f.h.send(&[budget(), ix_propose(&PROGRAM_ID, &f.bunker, &hash, 0, &sig)], &[]).unwrap();
    let sig = f.keys[1].sign(&f.msg(0, &hash));
    f.h.send(&[budget(), ix_approve(&PROGRAM_ID, &f.bunker, 1, &sig)], &[]).unwrap();
    let ix = Instruction {
        program_id: PROGRAM_ID,
        accounts: vec![solana_instruction::AccountMeta::new(f.bunker, false)],
        data: [&[5u8][..], &bytes].concat(),
    };
    assert_eq!(code(f.h.send(&[ix], &[])), InstructionError::InvalidInstructionData);
}

#[test]
fn replace_key_then_old_key_rejected() {
    let mut f = setup();
    let new_k = FalconKey::generate();
    let a = replace(1, &new_k.pk);
    f.approve_all(&a, &[0, 2]);
    f.exec(&a).expect("execute replace");
    assert_ne!(f.st().key1, vec![0u8; 1024]);

    // a fresh proposal by k0; the OLD k1 signs its approval -> BadSignature
    let h2 = f.approve_all(&set_t(2), &[0]);
    let sig = f.keys[1].sign(&f.msg(f.st().pn, &h2));
    let r = f.h.send(&[budget(), ix_approve(&PROGRAM_ID, &f.bunker, 1, &sig)], &[]);
    assert_eq!(code(r), is(BunkerError::BadSignature));
    // the new k1 works
    let sig = new_k.sign(&f.msg(f.st().pn, &h2));
    f.h.send(&[budget(), ix_approve(&PROGRAM_ID, &f.bunker, 1, &sig)], &[]).expect("new k1");
    assert_eq!(f.st().approvals, 0b011);
}

#[test]
fn replace_key_validation() {
    let mut f = setup();
    // duplicate of another present slot
    let a = replace(1, &f.keys[2].pk.clone());
    f.approve_all(&a, &[0, 2]);
    assert_eq!(code(f.exec(&a)), is(BunkerError::DuplicateKey));
    // bad header
    let mut bad = FalconKey::generate().pk;
    bad[0] = 0x0a;
    let a = replace(1, &bad);
    f.approve_all(&a, &[0, 2]);
    assert_eq!(code(f.exec(&a)), is(BunkerError::BadPubkey));
    // out-of-range index
    let a = replace(3, &FalconKey::generate().pk);
    f.approve_all(&a, &[0, 2]);
    assert_eq!(code(f.exec(&a)), is(BunkerError::KeyIndexOutOfRange));
    // a failed execute leaves the stored key untouched and the proposal pending
    let st = f.st();
    assert_eq!((st.pending, st.approvals), (1, 0b101));
    let mut expect = Vec::new();
    expect.extend_from_slice(
        &solana_falcon512::Falcon512Pubkey::<false>::try_from_slice(&f.keys[1].pk)
            .unwrap()
            .try_prepare_pubkey()
            .unwrap()
            .as_bytes()[..],
    );
    assert_eq!(st.key1, expect);
}

#[test]
fn set_threshold_3_requires_all_three() {
    let mut f = setup();
    let a = set_t(3);
    f.approve_all(&a, &[0, 1]);
    f.exec(&a).expect("execute threshold");
    assert_eq!(f.st().threshold, 3);

    // now two approvals are not enough
    let b = replace(0, &f.keys[0].pk.clone());
    let hash = f.approve_all(&b, &[1, 2]);
    assert_eq!(code(f.exec(&b)), is(BunkerError::InsufficientApprovals));
    // all three are (the third approval joins the same pending proposal at the same nonce)
    let sig = f.keys[0].sign(&f.msg(f.st().nonce, &hash));
    f.h.send(&[budget(), ix_approve(&PROGRAM_ID, &f.bunker, 0, &sig)], &[]).expect("third approval");
    f.exec(&b).expect("three approvals");
}

#[test]
fn set_threshold_bounds() {
    let mut f = setup();
    for t in [0u8, 4] {
        let a = set_t(t);
        f.approve_all(&a, &[0, 1]);
        assert_eq!(code(f.exec(&a)), is(BunkerError::BadThreshold));
    }
    let a = set_t(1);
    f.approve_all(&a, &[0, 1]);
    f.exec(&a).unwrap();
    assert_eq!(f.st().threshold, 1);
    // threshold 1: the proposer alone suffices
    let a = set_t(2);
    f.approve_all(&a, &[2]);
    f.exec(&a).unwrap();
    assert_eq!(f.st().threshold, 2);
}

#[test]
fn execute_clears_pending_and_old_approvals_unusable() {
    let mut f = setup();
    let a = set_t(3);
    let hash = f.approve_all(&a, &[0, 1]);
    let before = f.st();
    f.exec(&a).unwrap();
    let after = f.st();
    assert_eq!((after.pending, after.approvals), (0, 0));
    // the execution consumes the nonce (Propose and Approve did not move it)
    assert_eq!(after.nonce, before.nonce + 1);
    // a second execute of the same bytes has nothing pending
    assert_eq!(code(f.exec(&a)), is(BunkerError::NoPending));
    // old approvals are gone: approving with k2 (sig at the executed nonce) has nothing to attach to
    let sig = f.keys[2].sign(&f.msg(before.nonce, &hash));
    let r = f.h.send(&[budget(), ix_approve(&PROGRAM_ID, &f.bunker, 2, &sig)], &[]);
    assert_eq!(code(r), is(BunkerError::NoPending));
}

#[test]
fn replay_executed_action_fails() {
    let mut f = setup();
    let a = set_t(3);
    let hash = f.approve_all(&a, &[0, 1]);
    let n0 = f.st().nonce; // the nonce every signature for this proposal was made at
    let propose_sig = f.keys[0].sign(&f.msg(n0, &hash));
    let approve_sig = f.keys[1].sign(&f.msg(n0, &hash));
    f.exec(&a).unwrap();
    assert_eq!(f.st().nonce, n0 + 1);

    // replay either signature as a Propose: the nonce has moved on
    for (i, sig) in [(0u8, &propose_sig), (1, &approve_sig)] {
        let r = f.h.send(&[budget(), ix_propose(&PROGRAM_ID, &f.bunker, &hash, i, sig)], &[]);
        assert_eq!(code(r), is(BunkerError::BadSignature));
    }
    // replay as an Approve: nothing is pending
    let r = f.h.send(&[budget(), ix_approve(&PROGRAM_ID, &f.bunker, 1, &approve_sig)], &[]);
    assert_eq!(code(r), is(BunkerError::NoPending));
    // and as a one-shot (threshold is now 3, so with a third nonce-n0 signature): the nonce has moved on
    let k2_sig = f.keys[2].sign(&f.msg(n0, &hash));
    let sigs = [(0, propose_sig), (1, approve_sig), (2, k2_sig)];
    let ix = stake_bunker_cli::tx::ix_execute_with_sigs(&PROGRAM_ID, &f.bunker, &a, &sigs, &[]);
    assert_eq!(code(f.h.send_v1(&[ix], &[], 600_000).0), is(BunkerError::BadSignature));
    assert_eq!(f.st().pending, 0);
    assert_eq!(f.st().threshold, 3);
    assert_eq!(f.st().nonce, n0 + 1);
}

#[test]
fn single_approval_is_not_quorum_at_threshold_2() {
    let mut f = setup();
    let a = set_t(1);
    f.approve_all(&a, &[2]);
    assert_eq!(code(f.exec(&a)), is(BunkerError::InsufficientApprovals));
}

#[test]
fn execute_replace_key_cu_and_size() {
    let mut f = setup();
    let new_k = FalconKey::generate();
    let a = replace(1, &new_k.pk);
    f.approve_all(&a, &[0, 2]);
    let ix = ix_execute(&PROGRAM_ID, &f.bunker, &a, &[]);
    let measure = |f: &mut Fixture, ix: Instruction| {
        // built by hand, so the Lean verifier account is added here (identity under Rust)
        let msg = Message::new(&for_variant(&[budget(), ix]), Some(&f.h.payer.pubkey()));
        let tx = Transaction::new(&[&f.h.payer], msg, f.h.svm.latest_blockhash());
        let len = wire_len(&tx);
        let meta = f.h.svm.send_transaction(tx).expect("execute");
        (len, meta.compute_units_consumed)
    };
    let (len, cu) = measure(&mut f, ix);
    assert!(len <= 1232, "tx {len} bytes");
    println!("EXECUTE_REPLACE_KEY variant={:?} tx_bytes={len} cu={cu}", variant());

    let a = set_t(3);
    f.approve_all(&a, &[0, 2]);
    let ix = ix_execute(&PROGRAM_ID, &f.bunker, &a, &[]);
    let (len, cu) = measure(&mut f, ix);
    assert!(len <= 1232);
    println!("EXECUTE_SET_THRESHOLD variant={:?} tx_bytes={len} cu={cu}", variant());
}

/// Legacy tx wire size: compact-u16 signature count (1 byte for < 128) + signatures + message.
fn wire_len(tx: &Transaction) -> usize {
    1 + tx.signatures.len() * 64 + tx.message.serialize().len()
}
