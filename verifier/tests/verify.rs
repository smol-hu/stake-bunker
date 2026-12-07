use litesvm::{
    types::{TransactionMetadata, TransactionResult},
    LiteSVM,
};
use solana_falcon512::Falcon512Pubkey;
use solana_instruction::{error::InstructionError, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solana_transaction_error::TransactionError;
use stake_bunker_cli::{falcon_keys::FalconKey, tx::LEAN_VERIFIER_ID};

/// ComputeBudget SetComputeUnitLimit(400_000).
fn budget() -> Instruction {
    let mut data = vec![2u8];
    data.extend_from_slice(&400_000u32.to_le_bytes());
    Instruction { program_id: solana_sdk_ids::compute_budget::ID, accounts: vec![], data }
}

struct Env {
    svm: LiteSVM,
    payer: Keypair,
}

impl Env {
    fn new() -> Env {
        let mut svm = LiteSVM::new();
        let target = std::env::var("CARGO_TARGET_DIR")
            .map(std::path::PathBuf::from)
            .unwrap_or_else(|_| std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../target"));
        let so = target.join("deploy").join("falcon_verify.so");
        if !so.exists() {
            panic!(
                "verifier binary not found at {}; build it first, from the repository root, with: \
                 cargo build-sbf --manifest-path verifier/Cargo.toml",
                so.display()
            );
        }
        svm.add_program_from_file(LEAN_VERIFIER_ID, &so).expect("load falcon_verify.so");
        let payer = Keypair::new();
        svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
        Env { svm, payer }
    }

    fn try_call(&mut self, data: Vec<u8>) -> TransactionResult {
        let ixs = [
            budget(),
            Instruction { program_id: LEAN_VERIFIER_ID, accounts: vec![], data },
        ];
        let msg = Message::new(&ixs, Some(&self.payer.pubkey()));
        let tx = Transaction::new(&[&self.payer], msg, self.svm.latest_blockhash());
        let res = self.svm.send_transaction(tx);
        self.svm.expire_blockhash();
        res
    }

    fn call(&mut self, data: Vec<u8>) -> TransactionMetadata {
        self.try_call(data).expect("verifier call succeeds")
    }
}

fn verify_data(prepared: &[u8], sig: &[u8], msg: &[u8]) -> Vec<u8> {
    let mut d = vec![1u8];
    d.extend_from_slice(prepared);
    d.extend_from_slice(sig);
    d.extend_from_slice(msg);
    d
}

fn prepare_data(raw: &[u8]) -> Vec<u8> {
    let mut d = vec![0u8];
    d.extend_from_slice(raw);
    d
}

fn prepared_by_crate(raw: &[u8]) -> [u8; 1024] {
    *Falcon512Pubkey::<false>::try_from_slice(raw).unwrap().try_prepare_pubkey().unwrap().as_bytes()
}

const MSG: &[u8] = b"approve action 0xabc at nonce 7";

#[test]
fn prepare_valid_key_matches_crate() {
    let mut env = Env::new();
    let key = FalconKey::generate();
    let meta = env.call(prepare_data(&key.pk));
    assert_eq!(meta.return_data.program_id, LEAN_VERIFIER_ID);
    assert_eq!(meta.return_data.data.len(), 1024);
    assert_eq!(meta.return_data.data, prepared_by_crate(&key.pk));
}

#[test]
fn prepare_bad_header_returns_nothing() {
    let mut env = Env::new();
    let mut raw = FalconKey::generate().pk;
    raw[0] = 0x0a;
    let meta = env.call(prepare_data(&raw));
    assert!(meta.return_data.data.is_empty());
}

#[test]
fn verify_valid_returns_1() {
    let mut env = Env::new();
    let key = FalconKey::generate();
    let sig = key.sign(MSG);
    let meta = env.call(verify_data(&prepared_by_crate(&key.pk), &sig, MSG));
    assert_eq!(meta.return_data.program_id, LEAN_VERIFIER_ID);
    assert_eq!(meta.return_data.data, [1]);
}

#[test]
fn verify_wrong_message_returns_0() {
    let mut env = Env::new();
    let key = FalconKey::generate();
    let sig = key.sign(MSG);
    let meta = env.call(verify_data(&prepared_by_crate(&key.pk), &sig, b"another message"));
    assert_eq!(meta.return_data.data, [0]);
}

#[test]
fn verify_wrong_key_returns_0() {
    let mut env = Env::new();
    let key = FalconKey::generate();
    let other = FalconKey::generate();
    let sig = key.sign(MSG);
    let meta = env.call(verify_data(&prepared_by_crate(&other.pk), &sig, MSG));
    assert_eq!(meta.return_data.data, [0]);
}

#[test]
fn verify_corrupted_signature_returns_0() {
    let mut env = Env::new();
    let key = FalconKey::generate();
    let mut sig = key.sign(MSG);
    sig[100] ^= 0x01; // inside the compressed s2 body (header 1 + nonce 40 precede it)
    let meta = env.call(verify_data(&prepared_by_crate(&key.pk), &sig, MSG));
    assert_eq!(meta.return_data.data, [0]);
}

#[test]
fn verify_unusable_prepared_key_returns_0() {
    let mut env = Env::new();
    let key = FalconKey::generate();
    let sig = key.sign(MSG);
    let bad = [0xffu8; 1024]; // coefficients out of range
    let meta = env.call(verify_data(&bad, &sig, MSG));
    assert_eq!(meta.return_data.data, [0]);
}

#[test]
fn verify_all_signature_lengths() {
    let mut env = Env::new();
    let key = FalconKey::generate();
    let prepared = prepared_by_crate(&key.pk);
    for i in 0..200u32 {
        let msg = format!("message number {i}").into_bytes();
        let sig = key.sign(&msg);
        let meta = env.call(verify_data(&prepared, &sig, &msg));
        assert_eq!(meta.return_data.data, [1], "signature {i}");
    }
}

#[test]
fn malformed_input_is_invalid_instruction_data() {
    let mut env = Env::new();
    let cases: Vec<Vec<u8>> = vec![
        vec![],
        vec![9],
        [vec![0u8], vec![0u8; 896]].concat(),
        [vec![0u8], vec![0u8; 898]].concat(),
        [vec![1u8], vec![0u8; 1689]].concat(),
    ];
    for data in cases {
        let len = data.len();
        let err = env.try_call(data).expect_err("must fail").err;
        assert_eq!(
            err,
            TransactionError::InstructionError(1, InstructionError::InvalidInstructionData),
            "input of {len} bytes"
        );
    }
}

#[test]
fn verify_cu_is_under_200k() {
    let mut env = Env::new();
    let key = FalconKey::generate();
    let sig = key.sign(MSG);
    let prepared = prepared_by_crate(&key.pk);
    let verify = env.call(verify_data(&prepared, &sig, MSG));
    let prepare = env.call(prepare_data(&key.pk));
    println!("verify CU = {}, prepare CU = {}", verify.compute_units_consumed, prepare.compute_units_consumed);
    assert!(verify.compute_units_consumed < 200_000);
}
