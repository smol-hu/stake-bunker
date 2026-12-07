//! Behaviour that only the Lean build has or that only matters there: the pinned
//! `falcon-verify` account, error encoding through the Lean entrypoint, and verdicts from the
//! verifier mapped to the bunker's own error codes. Every test returns early unless
//! `BUNKER_VARIANT=lean`.

mod common;

use common::{budget, load_program, variant, Harness, Variant, PROGRAM_ID};
use litesvm::types::{TransactionMetadata, TransactionResult};
use solana_instruction::{error::InstructionError, AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_pubkey::Pubkey;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solana_transaction_error::TransactionError;
use stake_bunker_cli::{
    falcon_keys::FalconKey,
    tx::{
        bunker_pda, ix_add_key, ix_approve, ix_execute, ix_execute_with_sigs, ix_finalize, ix_init, ix_propose,
        with_verifier, LEAN_VERIFIER_ID,
    },
};
use stake_bunker_core::{action_hash, approval_message, Action, MAX_ENCODED_LEN};
use stake_bunker_program::BunkerError;

const ID: [u8; 32] = [43; 32];
const HASH: [u8; 32] = [5; 32];
const FAKE_VERIFIER_BUILD: &str =
    "scripts/w bash scripts/build-lean.sh LeanBunkerTest.FakeVerifier LeanBunkerTest.FakeVerifier.entrypoint fake_verifier";

/// `None` (the test passes trivially) unless the Lean variant is selected.
fn lean() -> Option<Harness> {
    (variant() == Variant::Lean).then(Harness::new)
}

fn err(res: litesvm::types::TransactionResult) -> InstructionError {
    match res.expect_err("expected failure").err {
        TransactionError::InstructionError(_, e) => e,
        other => panic!("unexpected tx error: {other:?}"),
    }
}

fn bunker_data(h: &Harness, me: &Keypair) -> Vec<u8> {
    h.svm.get_account(&bunker_pda(&PROGRAM_ID, &me.pubkey(), &ID).0).expect("bunker exists").data
}

/// A fresh bunker with `key_count` slots (threshold 1) and nothing else.
fn init(h: &mut Harness, me: &Keypair, key_count: u8) {
    let ix = ix_init(&PROGRAM_ID, &h.payer.pubkey(), &me.pubkey(), &ID, 1, key_count);
    h.send(&[ix], &[me]).expect("init");
}

fn add(h: &mut Harness, me: &Keypair, index: u8, raw: &[u8; 897]) -> litesvm::types::TransactionResult {
    h.send(&[ix_add_key(&PROGRAM_ID, &me.pubkey(), &ID, index, raw)], &[me])
}

/// `AlreadyFinalized` is `Custom(0)`, which the Lean entrypoint must encode as
/// `0x1_0000_0000`: a raw 0 would read as success and keep the write.
#[test]
fn custom_zero_is_reported_as_an_error() {
    let Some(mut h) = lean() else { return };
    let me = Keypair::new();
    init(&mut h, &me, 1);
    add(&mut h, &me, 0, &FalconKey::generate().pk).expect("add key");
    h.send(&[ix_finalize(&PROGRAM_ID, &me.pubkey(), &ID)], &[&me]).expect("finalize");
    let before = bunker_data(&h, &me);
    assert_eq!(err(add(&mut h, &me, 0, &FalconKey::generate().pk)), InstructionError::Custom(0));
    assert_eq!(bunker_data(&h, &me), before);
}

/// The header byte is right but the key does not decode: the verifier returns no data,
/// and the bunker fails with its own `BadPubkey` (12), not a verifier error.
#[test]
fn undecodable_key_with_good_header_is_bad_pubkey() {
    let Some(mut h) = lean() else { return };
    let me = Keypair::new();
    init(&mut h, &me, 1);
    let mut junk = [0xffu8; 897];
    junk[0] = 0x09;
    assert_eq!(err(add(&mut h, &me, 0, &junk)), InstructionError::Custom(12));
    assert_eq!(bunker_data(&h, &me)[5], 0, "key_present");
}

type Send<'a> = &'a dyn Fn(&mut Harness, Instruction) -> TransactionResult;

/// Sends one bunker instruction as given (no verifier rewrite) in a legacy transaction, with the
/// 400k compute budget except for AddKey (its transaction is at the size limit).
fn legacy<'a>(signers: &'a [&'a Keypair]) -> impl Fn(&mut Harness, Instruction) -> TransactionResult + 'a {
    move |h: &mut Harness, ix: Instruction| {
        let ixs = if ix.data[0] == 1 { vec![ix] } else { vec![budget(), ix] };
        h.send_raw(&ixs, signers)
    }
}

/// Sends one bunker instruction as given in a v1 transaction (ExecuteWithSigs with 2+ entries
/// does not fit a legacy one), printing its size if it succeeds.
fn v1(h: &mut Harness, ix: Instruction) -> TransactionResult {
    let (res, size) = h.send_v1_raw(&[ix], &[], 600_000);
    if res.is_ok() {
        println!("v1 tx {size} bytes"); // only the successful send (expected failures are silent)
    }
    res
}

/// Under Lean, `plain` (no verifier account) must be refused with the verifier slot `at` empty
/// (`NotEnoughAccountKeys`) or holding any of `fakes` (`IncorrectProgramId`), leaving the bunker
/// unchanged; with the pinned verifier in that slot it must succeed (its metadata is returned).
#[allow(deprecated)] // `NotEnoughAccountKeys` is what the runtime reports for that ProgramError
fn only_the_pinned_verifier(h: &mut Harness, me: &Keypair, plain: &Instruction, at: usize, send: Send, fakes: &[Pubkey]) -> TransactionMetadata {
    let what = plain.data[0];
    let before = bunker_data(h, me);
    for fake in fakes {
        let mut ix = plain.clone();
        ix.accounts.insert(at, AccountMeta::new_readonly(*fake, false));
        assert_eq!(err(send(h, ix)), InstructionError::IncorrectProgramId, "tag {what}, verifier {fake}");
    }
    assert_eq!(err(send(h, plain.clone())), InstructionError::NotEnoughAccountKeys, "tag {what}");
    assert_eq!(bunker_data(h, me), before, "tag {what}");

    // the pinned verifier in the same slot works
    let mut ix = plain.clone();
    ix.accounts.insert(at, AccountMeta::new_readonly(LEAN_VERIFIER_ID, false));
    send(h, ix).unwrap_or_else(|e| panic!("tag {what} with the pinned verifier: {e:?}"))
}

fn encode(a: &Action) -> Vec<u8> {
    let mut buf = [0u8; MAX_ENCODED_LEN];
    let n = a.encode(&mut buf);
    buf[..n].to_vec()
}

fn nonce(d: &[u8]) -> u64 {
    u64::from_le_bytes(d[72..80].try_into().unwrap())
}

/// The account after the bunker must be the pinned `falcon-verify`: the same program
/// deployed at another address, or any other program, is refused before any CPI. Checked for
/// AddKey (verifier third), Propose, Approve, Execute and ExecuteWithSigs (verifier second).
#[test]
fn verifier_must_be_the_pinned_program() {
    let Some(mut h) = lean() else { return };
    let other = Pubkey::new_unique();
    load_program(&mut h.svm, other, "falcon_verify.so", "cargo build-sbf --manifest-path verifier/Cargo.toml");
    let fakes = [other, solana_sdk_ids::system_program::ID];
    let me = Keypair::new();
    let keys = [FalconKey::generate(), FalconKey::generate()];
    init(&mut h, &me, 2);

    let ix = ix_add_key(&PROGRAM_ID, &me.pubkey(), &ID, 0, &keys[0].pk);
    only_the_pinned_verifier(&mut h, &me, &ix, 2, &legacy(&[&me]), &fakes);
    assert_eq!(bunker_data(&h, &me)[5], 0b01, "key_present");
    add(&mut h, &me, 1, &keys[1].pk).expect("add key 1");
    h.send(&[ix_finalize(&PROGRAM_ID, &me.pubkey(), &ID)], &[&me]).expect("finalize");

    let bunker = bunker_pda(&PROGRAM_ID, &me.pubkey(), &ID).0;
    let msg = |nonce: u64, hash: &[u8; 32]| approval_message(PROGRAM_ID.as_array(), bunker.as_array(), nonce, hash);
    let ix = ix_propose(&PROGRAM_ID, &bunker, &HASH, 0, &keys[0].sign(&msg(0, &HASH)));
    only_the_pinned_verifier(&mut h, &me, &ix, 1, &legacy(&[]), &fakes);
    let d = bunker_data(&h, &me);
    assert_eq!((d[6], d[7], &d[80..112]), (1, 0b01, &HASH[..]), "pending, approvals, pending_hash");

    let ix = ix_approve(&PROGRAM_ID, &bunker, 1, &keys[1].sign(&msg(0, &HASH)));
    only_the_pinned_verifier(&mut h, &me, &ix, 1, &legacy(&[]), &fakes);
    assert_eq!(bunker_data(&h, &me)[7], 0b11, "approvals");

    // Execute SetThreshold(2): threshold is 1, so k0's Propose (replacing HASH) is the quorum.
    let a = Action::SetThreshold { threshold: 2 };
    let ah = action_hash(&encode(&a));
    h.send(&[budget(), ix_propose(&PROGRAM_ID, &bunker, &ah, 0, &keys[0].sign(&msg(0, &ah)))], &[]).expect("propose");
    let meta = only_the_pinned_verifier(&mut h, &me, &ix_execute(&PROGRAM_ID, &bunker, &a, &[]), 1, &legacy(&[]), &fakes);
    println!("EXECUTE_SET_THRESHOLD (pinned-verifier test) cu={}", meta.compute_units_consumed);
    let d = bunker_data(&h, &me);
    assert_eq!((d[3], d[6], d[7], nonce(&d)), (2, 0, 0, 1), "threshold, pending, approvals, nonce");

    // ExecuteWithSigs SetThreshold(1), both keys at nonce 1 (a v1 transaction); it also clears
    // the proposal pending at that nonce.
    h.send(&[budget(), ix_propose(&PROGRAM_ID, &bunker, &HASH, 0, &keys[0].sign(&msg(1, &HASH)))], &[]).expect("propose");
    let a = Action::SetThreshold { threshold: 1 };
    let ah = action_hash(&encode(&a));
    let sigs = [(0u8, keys[0].sign(&msg(1, &ah))), (1, keys[1].sign(&msg(1, &ah)))];
    let ix = ix_execute_with_sigs(&PROGRAM_ID, &bunker, &a, &sigs, &[]);
    let meta = only_the_pinned_verifier(&mut h, &me, &ix, 1, &v1, &fakes);
    println!("EXECUTE_WITH_SIGS_2 SetThreshold (pinned-verifier test) cu={}", meta.compute_units_consumed);
    let d = bunker_data(&h, &me);
    assert_eq!((d[3], d[6], d[7], nonce(&d)), (1, 0, 0, 2), "threshold, pending, approvals, nonce");
}

/// The verifier check comes before every state check: on an UN-finalized bunker a wrong
/// verifier gives `IncorrectProgramId`, not `NotFinalized`, for every voting and execution tag;
/// with the pinned verifier the same instructions reach `NotFinalized`.
#[test]
fn verifier_check_precedes_the_state_checks() {
    let Some(mut h) = lean() else { return };
    let other = Pubkey::new_unique();
    load_program(&mut h.svm, other, "falcon_verify.so", "cargo build-sbf --manifest-path verifier/Cargo.toml");
    let fake = Pubkey::new_unique();
    load_program(&mut h.svm, fake, "fake_verifier.so", FAKE_VERIFIER_BUILD);
    let me = Keypair::new();
    init(&mut h, &me, 2);
    add(&mut h, &me, 0, &FalconKey::generate().pk).expect("add key 0");
    add(&mut h, &me, 1, &FalconKey::generate().pk).expect("add key 1");
    let bunker = bunker_pda(&PROGRAM_ID, &me.pubkey(), &ID).0;
    let junk = [0u8; 666];
    let a = Action::SetThreshold { threshold: 1 };
    let plain = [
        ix_propose(&PROGRAM_ID, &bunker, &HASH, 0, &junk),
        ix_approve(&PROGRAM_ID, &bunker, 1, &junk),
        ix_execute(&PROGRAM_ID, &bunker, &a, &[]),
        ix_execute_with_sigs(&PROGRAM_ID, &bunker, &a, &[(0, junk)], &[]),
    ];
    let before = bunker_data(&h, &me);
    for ix in &plain {
        let what = ix.data[0];
        for v in [other, fake, LEAN_VERIFIER_ID] {
            let mut ix = ix.clone();
            ix.accounts.insert(1, AccountMeta::new_readonly(v, false));
            let want = if v == LEAN_VERIFIER_ID {
                InstructionError::Custom(BunkerError::NotFinalized as u32)
            } else {
                InstructionError::IncorrectProgramId
            };
            assert_eq!(err(h.send_raw(&[budget(), ix], &[])), want, "tag {what}, verifier {v}");
        }
    }
    assert_eq!(bunker_data(&h, &me), before);
}

/// A finalized 2-key bunker with threshold 1 and the keys; `bunker` is its address.
fn finalized(h: &mut Harness, me: &Keypair) -> ([FalconKey; 2], Pubkey) {
    let keys = [FalconKey::generate(), FalconKey::generate()];
    init(h, me, 2);
    add(h, me, 0, &keys[0].pk).expect("add key 0");
    add(h, me, 1, &keys[1].pk).expect("add key 1");
    h.send(&[ix_finalize(&PROGRAM_ID, &me.pubkey(), &ID)], &[me]).expect("finalize");
    (keys, bunker_pda(&PROGRAM_ID, &me.pubkey(), &ID).0)
}

/// Execute and ExecuteWithSigs count the action's accounts after `bunker, verifier`, exactly:
/// ReplaceKey and SetThreshold take none, so a third account is `InvalidAccountData`, and the
/// failed attempt changes nothing.
#[test]
fn execute_accounts_are_counted_after_the_verifier() {
    let Some(mut h) = lean() else { return };
    let me = Keypair::new();
    let (keys, bunker) = finalized(&mut h, &me);
    let msg = |nonce: u64, hash: &[u8; 32]| approval_message(PROGRAM_ID.as_array(), bunker.as_array(), nonce, hash);
    let a = Action::SetThreshold { threshold: 1 };
    let ah = action_hash(&encode(&a));
    let extra = AccountMeta::new_readonly(Pubkey::new_unique(), false);

    h.send(&[budget(), ix_propose(&PROGRAM_ID, &bunker, &ah, 0, &keys[0].sign(&msg(0, &ah)))], &[]).expect("propose");
    let before = bunker_data(&h, &me);
    let mut ix = with_verifier(ix_execute(&PROGRAM_ID, &bunker, &a, &[]), &LEAN_VERIFIER_ID);
    ix.accounts.push(extra.clone());
    assert_eq!(err(h.send_raw(&[budget(), ix], &[])), InstructionError::InvalidAccountData, "execute");
    let sigs = [(0u8, keys[0].sign(&msg(0, &ah)))];
    let mut ix = with_verifier(ix_execute_with_sigs(&PROGRAM_ID, &bunker, &a, &sigs, &[]), &LEAN_VERIFIER_ID);
    ix.accounts.push(extra);
    assert_eq!(err(h.send_raw(&[budget(), ix], &[])), InstructionError::InvalidAccountData, "execute with sigs");
    assert_eq!(bunker_data(&h, &me), before);

    // exactly `bunker, verifier`
    h.send(&[budget(), ix_execute(&PROGRAM_ID, &bunker, &a, &[])], &[]).expect("execute");
    assert_eq!(nonce(&bunker_data(&h, &me)), 1);
}

/// `nonce + 1` at `u64::MAX` fails `ArithmeticOverflow` on both execution paths (SPEC §5; the
/// branch the SPEC lists as untested, reachable here only by writing the account directly).
/// ExecuteWithSigs checks it before any signature, as `execute.rs` does.
#[test]
fn nonce_overflow_is_arithmetic_overflow() {
    let Some(mut h) = lean() else { return };
    let me = Keypair::new();
    let (keys, bunker) = finalized(&mut h, &me);
    let mut acct = h.svm.get_account(&bunker).unwrap();
    acct.data[72..80].copy_from_slice(&u64::MAX.to_le_bytes());
    h.svm.set_account(bunker, acct).unwrap();
    let a = Action::SetThreshold { threshold: 1 };
    let ah = action_hash(&encode(&a));
    let msg = approval_message(PROGRAM_ID.as_array(), bunker.as_array(), u64::MAX, &ah);
    h.send(&[budget(), ix_propose(&PROGRAM_ID, &bunker, &ah, 0, &keys[0].sign(&msg))], &[]).expect("propose at u64::MAX");
    let before = bunker_data(&h, &me);
    assert_eq!(err(h.send(&[budget(), ix_execute(&PROGRAM_ID, &bunker, &a, &[])], &[])), InstructionError::ArithmeticOverflow);
    let ix = ix_execute_with_sigs(&PROGRAM_ID, &bunker, &a, &[(0, [0u8; 666])], &[]);
    assert_eq!(err(h.send(&[budget(), ix], &[])), InstructionError::ArithmeticOverflow);
    assert_eq!(bunker_data(&h, &me), before);
}

/// `cpiVerify` accepts only the return data `[1]` (valid) or `[0]` (invalid) from the pinned
/// verifier. A program at the pinned address that answers anything else (no return data, `[2]`,
/// two bytes) makes Propose and Approve fail `InvalidAccountData`, never succeed or report
/// `BadSignature`. `fake_verifier.so` picks its answer from the signature's first byte.
#[test]
fn verdict_other_than_one_or_zero_is_refused() {
    let Some(mut h) = lean() else { return };
    let me = Keypair::new();
    init(&mut h, &me, 2);
    add(&mut h, &me, 0, &FalconKey::generate().pk).expect("add key 0");
    add(&mut h, &me, 1, &FalconKey::generate().pk).expect("add key 1");
    h.send(&[ix_finalize(&PROGRAM_ID, &me.pubkey(), &ID)], &[&me]).expect("finalize");
    let bunker = bunker_pda(&PROGRAM_ID, &me.pubkey(), &ID).0;
    load_program(
        &mut h.svm,
        LEAN_VERIFIER_ID,
        "fake_verifier.so",
        FAKE_VERIFIER_BUILD,
    );

    let before = bunker_data(&h, &me);
    for mode in [0u8, 1, 2] {
        let mut sig = [0u8; 666];
        sig[0] = mode;
        let ix = ix_propose(&PROGRAM_ID, &bunker, &HASH, 0, &sig);
        assert_eq!(err(h.send(&[budget(), ix], &[])), InstructionError::InvalidAccountData, "propose, mode {mode}");
    }
    assert_eq!(bunker_data(&h, &me), before);

    // mode 3: the fake says `[1]`, which is how a pending proposal gets here
    let mut sig = [0u8; 666];
    sig[0] = 3;
    h.send(&[budget(), ix_propose(&PROGRAM_ID, &bunker, &HASH, 0, &sig)], &[]).expect("propose, verdict [1]");
    let before = bunker_data(&h, &me);
    assert_eq!((before[6], before[7]), (1, 0b01));
    for mode in [0u8, 1, 2] {
        let mut sig = [0u8; 666];
        sig[0] = mode;
        let ix = ix_approve(&PROGRAM_ID, &bunker, 1, &sig);
        assert_eq!(err(h.send(&[budget(), ix], &[])), InstructionError::InvalidAccountData, "approve, mode {mode}");
    }
    assert_eq!(bunker_data(&h, &me), before);
}

/// SPEC §6.2 order: `NoPending` and `AlreadyApproved` are decided before the signature is
/// verified, so a garbage signature still gets those errors (and costs no Verify CPI); the
/// signature is checked before anything is written.
#[test]
fn vote_state_checks_come_before_the_signature() {
    let Some(mut h) = lean() else { return };
    let me = Keypair::new();
    let k = FalconKey::generate();
    init(&mut h, &me, 2);
    add(&mut h, &me, 0, &k.pk).expect("add key 0");
    add(&mut h, &me, 1, &FalconKey::generate().pk).expect("add key 1");
    h.send(&[ix_finalize(&PROGRAM_ID, &me.pubkey(), &ID)], &[&me]).expect("finalize");
    let bunker = bunker_pda(&PROGRAM_ID, &me.pubkey(), &ID).0;
    let junk = [0u8; 666];
    let is = |e: BunkerError| InstructionError::Custom(e as u32);
    let vote = |h: &mut Harness, ix: Instruction| h.send(&[budget(), ix], &[]);

    assert_eq!(err(vote(&mut h, ix_approve(&PROGRAM_ID, &bunker, 1, &junk))), is(BunkerError::NoPending));
    let before = bunker_data(&h, &me);
    assert_eq!(err(vote(&mut h, ix_propose(&PROGRAM_ID, &bunker, &HASH, 0, &junk))), is(BunkerError::BadSignature));
    assert_eq!(bunker_data(&h, &me), before);

    let msg = approval_message(PROGRAM_ID.as_array(), bunker.as_array(), 0, &HASH);
    vote(&mut h, ix_propose(&PROGRAM_ID, &bunker, &HASH, 0, &k.sign(&msg))).expect("propose");
    assert_eq!(err(vote(&mut h, ix_propose(&PROGRAM_ID, &bunker, &HASH, 0, &junk))), is(BunkerError::AlreadyApproved));
    assert_eq!(err(vote(&mut h, ix_approve(&PROGRAM_ID, &bunker, 0, &junk))), is(BunkerError::AlreadyApproved));
    // another hash with a bad signature replaces nothing
    let before = bunker_data(&h, &me);
    assert_eq!(err(vote(&mut h, ix_propose(&PROGRAM_ID, &bunker, &[6; 32], 0, &junk))), is(BunkerError::BadSignature));
    assert_eq!(err(vote(&mut h, ix_approve(&PROGRAM_ID, &bunker, 1, &junk))), is(BunkerError::BadSignature));
    assert_eq!(bunker_data(&h, &me), before);
}

/// The verifier account adds 33 bytes to AddKey (key + index); the transaction must still fit
/// the legacy 1232-byte limit with a separate fee payer (SPEC §9).
#[test]
fn add_key_with_verifier_fits_a_legacy_transaction() {
    if variant() != Variant::Lean {
        return;
    }
    let (me, payer) = (Keypair::new(), Keypair::new());
    let ix = with_verifier(ix_add_key(&PROGRAM_ID, &me.pubkey(), &ID, 0, &[9u8; 897]), &LEAN_VERIFIER_ID);
    assert_eq!(ix.accounts.len(), 3);
    let tx = Transaction::new(&[&payer, &me], Message::new(&[ix], Some(&payer.pubkey())), Default::default());
    // legacy wire format: compact-u16 signature count + 64 per signature + message
    let len = 1 + 64 * tx.signatures.len() + tx.message.serialize().len();
    println!("AddKey tx size with the verifier: {len} bytes");
    assert!(len <= 1232, "tx is {len} bytes");
}

/// Accounts past the parser's 8-entry array (duplicates included) are counted and ignored, as
/// SPEC §6 says for tags 0–4.
#[test]
fn accounts_beyond_the_parser_capacity_are_ignored() {
    let Some(mut h) = lean() else { return };
    let me = Keypair::new();
    init(&mut h, &me, 1);
    add(&mut h, &me, 0, &FalconKey::generate().pk).expect("add key");
    let mut ix = ix_finalize(&PROGRAM_ID, &me.pubkey(), &ID);
    let extra: Vec<Pubkey> = (0..7).map(|_| Pubkey::new_unique()).collect();
    for k in extra.iter().chain(extra.iter().take(3)) {
        ix.accounts.push(AccountMeta::new_readonly(*k, false));
    }
    ix.accounts.push(AccountMeta::new_readonly(me.pubkey(), false)); // duplicate of account 0
    assert_eq!(ix.accounts.len(), 13);
    h.send(&[ix], &[&me]).expect("finalize with extra accounts");
    assert_eq!(bunker_data(&h, &me)[2], 1, "finalized");
}
