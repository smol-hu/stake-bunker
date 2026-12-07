//! Behaviour that only the Lean build has or that only matters there: the pinned
//! `falcon-verify` account, error encoding through the Lean entrypoint, and verdicts from the
//! verifier mapped to the bunker's own error codes. Every test returns early unless
//! `BUNKER_VARIANT=lean`.

mod common;

use common::{load_program, variant, Harness, Variant, PROGRAM_ID};
use solana_instruction::{error::InstructionError, AccountMeta};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_pubkey::Pubkey;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solana_transaction_error::TransactionError;
use stake_bunker_cli::{
    falcon_keys::FalconKey,
    tx::{bunker_pda, ix_add_key, ix_finalize, ix_init, with_verifier, LEAN_VERIFIER_ID},
};

const ID: [u8; 32] = [43; 32];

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

/// The account after the bunker must be the pinned `falcon-verify`: the same program
/// deployed at another address, or any other program, is refused before any CPI.
#[test]
#[allow(deprecated)] // `NotEnoughAccountKeys` is what the runtime reports for that ProgramError
fn verifier_must_be_the_pinned_program() {
    let Some(mut h) = lean() else { return };
    let other = Pubkey::new_unique();
    load_program(&mut h.svm, other, "falcon_verify.so", "cargo build-sbf --manifest-path verifier/Cargo.toml");
    let me = Keypair::new();
    init(&mut h, &me, 1);
    let before = bunker_data(&h, &me);
    let raw = FalconKey::generate().pk;
    let plain = ix_add_key(&PROGRAM_ID, &me.pubkey(), &ID, 0, &raw);

    for fake in [other, solana_sdk_ids::system_program::ID] {
        let mut ix = plain.clone();
        ix.accounts.insert(2, AccountMeta::new_readonly(fake, false));
        assert_eq!(err(h.send_raw(&[ix], &[&me])), InstructionError::IncorrectProgramId, "verifier {fake}");
    }
    assert_eq!(err(h.send_raw(&[plain.clone()], &[&me])), InstructionError::NotEnoughAccountKeys);
    assert_eq!(bunker_data(&h, &me), before);

    // the pinned verifier in the same slot works
    let mut ix = plain;
    ix.accounts.insert(2, AccountMeta::new_readonly(LEAN_VERIFIER_ID, false));
    h.send_raw(&[ix], &[&me]).expect("add key with the pinned verifier");
    assert_eq!(bunker_data(&h, &me)[5], 1, "key_present");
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
