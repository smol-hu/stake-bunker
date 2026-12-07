mod common;

use common::{Harness, PROGRAM_ID};
use pqcrypto_traits::sign::PublicKey as _;
use solana_falcon512::Falcon512Pubkey;
use solana_instruction::{error::InstructionError, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_pubkey::Pubkey;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solana_transaction_error::TransactionError;
use stake_bunker_cli::tx::{bunker_pda, ix_add_key, ix_finalize, ix_init};
use stake_bunker_program::{state::Bunker, BunkerError};

const ID: [u8; 32] = [42; 32];

fn raw_key() -> [u8; 897] {
    let (pk, _sk) = pqcrypto_falcon::falcon512::keypair();
    pk.as_bytes().try_into().expect("falcon512 public key is 897 bytes")
}

fn prepared(raw: &[u8; 897]) -> [u8; 1024] {
    *Falcon512Pubkey::<false>::from_bytes(*raw).prepare_pubkey().as_bytes()
}

fn custom(res: litesvm::types::TransactionResult) -> BunkerCode {
    match res.expect_err("expected failure").err {
        TransactionError::InstructionError(_, InstructionError::Custom(c)) => BunkerCode::Custom(c),
        TransactionError::InstructionError(_, e) => BunkerCode::Other(e),
        other => panic!("unexpected tx error: {other:?}"),
    }
}

#[derive(Debug, PartialEq)]
enum BunkerCode {
    Custom(u32),
    Other(InstructionError),
}

fn is(e: BunkerError) -> BunkerCode {
    BunkerCode::Custom(e as u32)
}

fn init(h: &mut Harness, init_kp: &Keypair, threshold: u8, key_count: u8) -> Result<(), BunkerCode> {
    let ix = ix_init(&PROGRAM_ID, &h.payer.pubkey(), &init_kp.pubkey(), &ID, threshold, key_count);
    h.send(&[ix], &[init_kp]).map(|_| ()).map_err(|e| custom(Err(e)))
}

fn add(h: &mut Harness, init_kp: &Keypair, index: u8, raw: &[u8; 897]) -> litesvm::types::TransactionResult {
    let ix = ix_add_key(&PROGRAM_ID, &init_kp.pubkey(), &ID, index, raw);
    h.send(&[ix], &[init_kp])
}

fn finalize(h: &mut Harness, init_kp: &Keypair) -> litesvm::types::TransactionResult {
    h.send(&[ix_finalize(&PROGRAM_ID, &init_kp.pubkey(), &ID)], &[init_kp])
}

fn bunker_data(h: &Harness, init_kp: &Keypair) -> Vec<u8> {
    h.svm.get_account(&bunker_pda(&PROGRAM_ID, &init_kp.pubkey(), &ID).0).expect("bunker exists").data
}

#[test]
fn init_add_finalize_happy_path() {
    let mut h = Harness::new();
    let me = Keypair::new();
    init(&mut h, &me, 2, 3).unwrap();

    let acct = h.svm.get_account(&bunker_pda(&PROGRAM_ID, &me.pubkey(), &ID).0).unwrap();
    assert_eq!(acct.owner, PROGRAM_ID);
    assert_eq!(acct.data.len(), Bunker::LEN);
    assert_eq!(acct.data[0], 1);

    let raws = [raw_key(), raw_key(), raw_key()];
    let mut cus = vec![];
    for (i, raw) in raws.iter().enumerate() {
        let meta = add(&mut h, &me, i as u8, raw).expect("add key");
        cus.push(meta.compute_units_consumed);
    }
    println!("AddKey compute units: {cus:?}");
    finalize(&mut h, &me).expect("finalize");

    let data = bunker_data(&h, &me);
    let b = Bunker::from_bytes(&data).unwrap();
    assert_eq!(b.finalized, 1);
    assert_eq!(b.threshold, 2);
    assert_eq!(b.key_count, 3);
    assert_eq!(b.key_present, 0b111);
    assert_eq!(b.initializer, me.pubkey().to_bytes());
    assert_eq!(b.bunker_id, ID);
    assert_eq!(b.nonce(), 0);
    assert_eq!(b.pending, 0);
    assert_eq!(b.bump, bunker_pda(&PROGRAM_ID, &me.pubkey(), &ID).1);
    for (i, raw) in raws.iter().enumerate() {
        assert_eq!(b.keys[i], prepared(raw), "key {i}");
    }
}

/// The payer and the initializer are the same key: the transaction lists it once, so the
/// program sees account 1 as a duplicate of account 0. Setup must work exactly as with two keys.
#[test]
fn init_with_payer_as_initializer() {
    let mut h = Harness::new();
    let me = Keypair::new();
    h.airdrop(&me.pubkey(), 1_000_000_000);
    let ix = ix_init(&PROGRAM_ID, &me.pubkey(), &me.pubkey(), &ID, 2, 3);
    let init_cu = h.send(&[ix], &[&me]).expect("init with payer = initializer").compute_units_consumed;
    let mut add_cu = vec![];
    for i in 0..3u8 {
        add_cu.push(add(&mut h, &me, i, &raw_key()).expect("add key").compute_units_consumed);
    }
    let fin_cu = finalize(&mut h, &me).expect("finalize").compute_units_consumed;
    println!("CU InitBunker {init_cu}, AddKey {add_cu:?}, Finalize {fin_cu}");

    let data = bunker_data(&h, &me);
    assert_eq!(data[4], 3, "key_count");
    let b = Bunker::from_bytes(&data).unwrap();
    assert_eq!((b.finalized, b.threshold, b.key_present), (1, 2, 0b111));
    assert_eq!(b.initializer, me.pubkey().to_bytes());
}

#[test]
fn finalize_rejects_missing_key() {
    let mut h = Harness::new();
    let me = Keypair::new();
    init(&mut h, &me, 2, 3).unwrap();
    add(&mut h, &me, 0, &raw_key()).unwrap();
    add(&mut h, &me, 2, &raw_key()).unwrap(); // slot 1 left empty
    assert_eq!(custom(finalize(&mut h, &me)), is(BunkerError::MissingKeys));
    assert_eq!(Bunker::from_bytes(&bunker_data(&h, &me)).unwrap().finalized, 0);
}

#[test]
fn rejects_threshold_0_and_gt_key_count() {
    for (t, n) in [(0u8, 3u8), (4, 3), (3, 2), (1, 0), (1, 4), (2, 1)] {
        let mut h = Harness::new();
        let me = Keypair::new();
        assert_eq!(init(&mut h, &me, t, n), Err(is(BunkerError::BadThreshold)), "t={t} n={n}");
        assert!(h.svm.get_account(&bunker_pda(&PROGRAM_ID, &me.pubkey(), &ID).0).is_none());
    }
    // boundary values are fine
    for (t, n) in [(1u8, 1u8), (1, 3), (3, 3)] {
        let mut h = Harness::new();
        init(&mut h, &Keypair::new(), t, n).unwrap();
    }
}

#[test]
fn non_initializer_cannot_add_key_or_finalize() {
    let mut h = Harness::new();
    let me = Keypair::new();
    let mallory = Keypair::new();
    init(&mut h, &me, 1, 1).unwrap();
    let real = bunker_pda(&PROGRAM_ID, &me.pubkey(), &ID).0;
    let mut ix = ix_add_key(&PROGRAM_ID, &mallory.pubkey(), &ID, 0, &raw_key());
    ix.accounts[1].pubkey = real;
    assert_eq!(
        custom(h.send(&[ix], &[&mallory])),
        BunkerCode::Other(InstructionError::IncorrectAuthority)
    );
    add(&mut h, &me, 0, &raw_key()).unwrap();
    let mut ix = ix_finalize(&PROGRAM_ID, &mallory.pubkey(), &ID);
    ix.accounts[1].pubkey = real;
    assert_eq!(
        custom(h.send(&[ix], &[&mallory])),
        BunkerCode::Other(InstructionError::IncorrectAuthority)
    );
    // initializer listed but not signing
    let mut ix = ix_finalize(&PROGRAM_ID, &me.pubkey(), &ID);
    ix.accounts[0].is_signer = false;
    assert_eq!(
        custom(h.send(&[ix], &[])),
        BunkerCode::Other(InstructionError::MissingRequiredSignature)
    );
    assert_eq!(Bunker::from_bytes(&bunker_data(&h, &me)).unwrap().finalized, 0);
}

#[test]
fn add_key_after_finalize_fails() {
    let mut h = Harness::new();
    let me = Keypair::new();
    init(&mut h, &me, 1, 2).unwrap();
    add(&mut h, &me, 0, &raw_key()).unwrap();
    add(&mut h, &me, 1, &raw_key()).unwrap();
    finalize(&mut h, &me).unwrap();
    let before = bunker_data(&h, &me);
    assert_eq!(custom(add(&mut h, &me, 0, &raw_key())), is(BunkerError::AlreadyFinalized));
    assert_eq!(custom(finalize(&mut h, &me)), is(BunkerError::AlreadyFinalized));
    assert_eq!(bunker_data(&h, &me), before);
}

#[test]
fn bad_pubkey_header_rejected() {
    let mut h = Harness::new();
    let me = Keypair::new();
    init(&mut h, &me, 1, 1).unwrap();
    let mut raw = raw_key();
    raw[0] = 0x0a;
    assert_eq!(custom(add(&mut h, &me, 0, &raw)), is(BunkerError::BadPubkey));
    // good header but out-of-range coefficients (all 0xff)
    let mut junk = [0xffu8; 897];
    junk[0] = 0x09;
    assert_eq!(custom(add(&mut h, &me, 0, &junk)), is(BunkerError::BadPubkey));
    assert_eq!(Bunker::from_bytes(&bunker_data(&h, &me)).unwrap().key_present, 0);
}

#[test]
fn add_key_slot_rules() {
    let mut h = Harness::new();
    let me = Keypair::new();
    init(&mut h, &me, 1, 2).unwrap();
    let k = raw_key();
    add(&mut h, &me, 0, &k).unwrap();
    assert_eq!(custom(add(&mut h, &me, 0, &raw_key())), is(BunkerError::KeySlotFilled));
    assert_eq!(custom(add(&mut h, &me, 2, &raw_key())), is(BunkerError::KeyIndexOutOfRange));
    assert_eq!(custom(add(&mut h, &me, 1, &k)), is(BunkerError::DuplicateKey));
    add(&mut h, &me, 1, &raw_key()).unwrap();
}

#[test]
fn init_cannot_be_rerun_and_rejects_wrong_accounts() {
    let mut h = Harness::new();
    let me = Keypair::new();
    init(&mut h, &me, 2, 3).unwrap();
    let before = bunker_data(&h, &me);
    // same initializer and id again
    assert_eq!(
        init(&mut h, &me, 1, 1),
        Err(BunkerCode::Other(InstructionError::AccountAlreadyInitialized))
    );
    assert_eq!(bunker_data(&h, &me), before);

    // bunker account that is not the PDA of the declared id
    let mut ix = ix_init(&PROGRAM_ID, &h.payer.pubkey(), &me.pubkey(), &[9; 32], 1, 1);
    ix.accounts[2].pubkey = Pubkey::new_unique();
    assert_eq!(custom(h.send(&[ix], &[&me])), is(BunkerError::AccountMismatch));

    // initializer must sign
    let mut ix = ix_init(&PROGRAM_ID, &h.payer.pubkey(), &me.pubkey(), &[9; 32], 1, 1);
    ix.accounts[1].is_signer = false;
    assert_eq!(
        custom(h.send(&[ix], &[])),
        BunkerCode::Other(InstructionError::MissingRequiredSignature)
    );

    // wrong system program
    let mut ix = ix_init(&PROGRAM_ID, &h.payer.pubkey(), &me.pubkey(), &[9; 32], 1, 1);
    ix.accounts[3].pubkey = Pubkey::new_unique();
    assert!(h.send(&[ix], &[&me]).is_err());
}

#[test]
fn init_survives_prefunded_pda() {
    // a griefer sends lamports to the (predictable) PDA before setup: just under what
    // the account needs (top-up path), then far more than it needs (no top-up).
    for extra in [None, Some(10_000_000_000u64)] {
        let mut h = Harness::new();
        let me = Keypair::new();
        let pda = bunker_pda(&PROGRAM_ID, &me.pubkey(), &ID).0;
        let min0 = h.svm.minimum_balance_for_rent_exemption(0);
        h.airdrop(&pda, extra.unwrap_or(min0));
        init(&mut h, &me, 2, 3).unwrap();
        let acct = h.svm.get_account(&pda).unwrap();
        assert_eq!(acct.owner, PROGRAM_ID);
        assert_eq!(acct.data.len(), Bunker::LEN);
        assert!(acct.lamports >= h.svm.minimum_balance_for_rent_exemption(Bunker::LEN));
        assert_eq!(Bunker::from_bytes(&acct.data).unwrap().threshold, 2);
    }
}

#[test]
fn setup_rejects_foreign_or_forged_bunker_account() {
    let mut h = Harness::new();
    let me = Keypair::new();
    init(&mut h, &me, 1, 1).unwrap();
    // a different (not PDA) account holding a copy of valid bunker bytes, owned by us
    let copy = Keypair::new().pubkey();
    let mut acct = h.svm.get_account(&bunker_pda(&PROGRAM_ID, &me.pubkey(), &ID).0).unwrap();
    acct.lamports = 10_000_000_000;
    h.svm.set_account(copy, acct).unwrap();
    let mut ix = ix_add_key(&PROGRAM_ID, &me.pubkey(), &ID, 0, &raw_key());
    ix.accounts[1].pubkey = copy;
    assert_eq!(custom(h.send(&[ix], &[&me])), is(BunkerError::AccountMismatch));

    // an account of another owner
    let foreign = Keypair::new().pubkey();
    let mut acct = h.svm.get_account(&bunker_pda(&PROGRAM_ID, &me.pubkey(), &ID).0).unwrap();
    acct.owner = Pubkey::new_unique();
    h.svm.set_account(foreign, acct).unwrap();
    let mut ix = ix_finalize(&PROGRAM_ID, &me.pubkey(), &ID);
    ix.accounts[1].pubkey = foreign;
    assert_eq!(
        custom(h.send(&[ix], &[&me])),
        BunkerCode::Other(InstructionError::IllegalOwner)
    );

    // read-only bunker account
    let mut ix = ix_finalize(&PROGRAM_ID, &me.pubkey(), &ID);
    ix.accounts[1].is_writable = false;
    assert!(h.send(&[ix], &[&me]).is_err());
}

#[test]
fn unknown_tag_rejected() {
    let mut h = Harness::new();
    let ix = Instruction { program_id: PROGRAM_ID, accounts: vec![], data: vec![99] };
    assert_eq!(
        custom(h.send(&[ix], &[])),
        BunkerCode::Other(InstructionError::InvalidInstructionData)
    );
}

#[test]
fn add_key_tx_under_1232_bytes() {
    let me = Keypair::new();
    let payer = Keypair::new();
    let ix = ix_add_key(&PROGRAM_ID, &me.pubkey(), &ID, 0, &raw_key());
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&[&payer, &me], msg, Default::default());
    let len = bincode_len(&tx);
    println!("AddKey tx size: {len} bytes");
    assert!(len <= 1232, "tx is {len} bytes");
}

fn bincode_len(tx: &Transaction) -> usize {
    // legacy wire format: compact-u16 sigs count + 64*sigs + message
    let msg = tx.message.serialize();
    1 + 64 * tx.signatures.len() + msg.len()
}

#[test]
fn front_run_with_same_id_gets_different_address() {
    let mut h = Harness::new();
    let victim = Keypair::new();
    let attacker = Keypair::new();
    // attacker inits first with the same id
    init(&mut h, &attacker, 1, 1).unwrap();
    init(&mut h, &victim, 2, 3).unwrap();
    let a = bunker_pda(&PROGRAM_ID, &attacker.pubkey(), &ID).0;
    let v = bunker_pda(&PROGRAM_ID, &victim.pubkey(), &ID).0;
    assert_ne!(a, v);
    let da = Bunker::from_bytes(&bunker_data(&h, &attacker)).unwrap().initializer;
    let dv = Bunker::from_bytes(&bunker_data(&h, &victim)).unwrap().initializer;
    assert_eq!(da, attacker.pubkey().to_bytes());
    assert_eq!(dv, victim.pubkey().to_bytes());
    // the attacker cannot touch the victim's bunker by pointing their own signature at it
    let mut ix = ix_finalize(&PROGRAM_ID, &attacker.pubkey(), &ID);
    ix.accounts[1].pubkey = v;
    assert_eq!(
        custom(h.send(&[ix], &[&attacker])),
        BunkerCode::Other(InstructionError::IncorrectAuthority)
    );
}
