//! Behaviour that only the Lean build has or that only matters there: the pinned
//! `falcon-verify` account, error encoding through the Lean entrypoint, and verdicts from the
//! verifier mapped to the bunker's own error codes. Every test returns early unless
//! `BUNKER_VARIANT=lean`.

mod common;

use common::{budget, load_program, variant, Harness, Variant, PROGRAM_ID};
use solana_instruction::{error::InstructionError, AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_pubkey::Pubkey;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solana_transaction_error::TransactionError;
use stake_bunker_cli::{
    falcon_keys::FalconKey,
    tx::{bunker_pda, ix_add_key, ix_approve, ix_finalize, ix_init, ix_propose, with_verifier, LEAN_VERIFIER_ID},
};
use stake_bunker_core::approval_message;
use stake_bunker_program::BunkerError;

const ID: [u8; 32] = [43; 32];
const HASH: [u8; 32] = [5; 32];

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

/// Under Lean, `plain` (no verifier account) must be refused with the verifier slot `at` empty
/// (`NotEnoughAccountKeys`) or holding any of `fakes` (`IncorrectProgramId`), leaving the bunker
/// unchanged; with the pinned verifier in that slot it must succeed. Propose and Approve get the
/// 400k compute budget (Falcon verify); AddKey goes alone (its transaction is at the size limit).
#[allow(deprecated)] // `NotEnoughAccountKeys` is what the runtime reports for that ProgramError
fn only_the_pinned_verifier(h: &mut Harness, me: &Keypair, plain: &Instruction, at: usize, signers: &[&Keypair], fakes: &[Pubkey]) {
    let what = plain.data[0];
    let send = |h: &mut Harness, ix: Instruction| {
        let ixs = if what == 1 { vec![ix] } else { vec![budget(), ix] };
        h.send_raw(&ixs, signers)
    };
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
    send(h, ix).unwrap_or_else(|e| panic!("tag {what} with the pinned verifier: {e:?}"));
}

/// The account after the bunker must be the pinned `falcon-verify`: the same program
/// deployed at another address, or any other program, is refused before any CPI. Checked for
/// AddKey (verifier third), Propose and Approve (verifier second).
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
    only_the_pinned_verifier(&mut h, &me, &ix, 2, &[&me], &fakes);
    assert_eq!(bunker_data(&h, &me)[5], 0b01, "key_present");
    add(&mut h, &me, 1, &keys[1].pk).expect("add key 1");
    h.send(&[ix_finalize(&PROGRAM_ID, &me.pubkey(), &ID)], &[&me]).expect("finalize");

    let bunker = bunker_pda(&PROGRAM_ID, &me.pubkey(), &ID).0;
    let msg = approval_message(PROGRAM_ID.as_array(), bunker.as_array(), 0, &HASH);
    let ix = ix_propose(&PROGRAM_ID, &bunker, &HASH, 0, &keys[0].sign(&msg));
    only_the_pinned_verifier(&mut h, &me, &ix, 1, &[], &fakes);
    let d = bunker_data(&h, &me);
    assert_eq!((d[6], d[7], &d[80..112]), (1, 0b01, &HASH[..]), "pending, approvals, pending_hash");

    let ix = ix_approve(&PROGRAM_ID, &bunker, 1, &keys[1].sign(&msg));
    only_the_pinned_verifier(&mut h, &me, &ix, 1, &[], &fakes);
    assert_eq!(bunker_data(&h, &me)[7], 0b11, "approvals");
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
        "scripts/w bash scripts/build-lean.sh LeanBunker.Testing.FakeVerifier LeanBunker.Testing.FakeVerifier.entrypoint fake_verifier",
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
