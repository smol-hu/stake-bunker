//! Task 2 feasibility spike (throwaway, removed in Task 3): runs `lean_spike.so`
//! (`lean/LeanBunker/Spike.lean`) against the real `falcon-verify`. Lean variant only:
//! every test returns early unless `BUNKER_VARIANT=lean`.
//! Build: `scripts/w bash scripts/build-lean.sh LeanBunker.Spike LeanBunker.Spike.entrypoint lean_spike`

mod common;

use common::{budget, load_program, variant, Variant};
use litesvm::{types::TransactionMetadata, LiteSVM};
use solana_falcon512::Falcon512Pubkey;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_pubkey::Pubkey;
use solana_signer::Signer;
use solana_transaction::Transaction;
use stake_bunker_cli::{falcon_keys::FalconKey, tx::LEAN_VERIFIER_ID};
use stake_bunker_core::approval_message;

const SPIKE_ID: Pubkey = Pubkey::new_from_array([0x5b; 32]);
const OUT_LEN: usize = 1064;

struct Spike {
    svm: LiteSVM,
    payer: Keypair,
    out: Pubkey,
}

/// `None` (test passes trivially) unless the Lean variant is selected.
fn spike() -> Option<Spike> {
    if variant() != Variant::Lean {
        return None;
    }
    let mut svm = LiteSVM::new();
    load_program(
        &mut svm,
        SPIKE_ID,
        "lean_spike.so",
        "scripts/w bash scripts/build-lean.sh LeanBunker.Spike LeanBunker.Spike.entrypoint lean_spike",
    );
    load_program(
        &mut svm,
        LEAN_VERIFIER_ID,
        "falcon_verify.so",
        "cargo build-sbf --manifest-path verifier/Cargo.toml",
    );
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let out = Pubkey::new_unique();
    let acct = solana_account::Account {
        lamports: svm.minimum_balance_for_rent_exemption(OUT_LEN),
        data: vec![0; OUT_LEN],
        owner: SPIKE_ID,
        executable: false,
        rent_epoch: 0,
    };
    svm.set_account(out, acct).unwrap();
    Some(Spike { svm, payer, out })
}

impl Spike {
    /// Run the spike with `[out (w)] ++ rest`; returns the metadata and out's data.
    fn run(&mut self, data: Vec<u8>, rest: Vec<AccountMeta>) -> (TransactionMetadata, Vec<u8>) {
        let mut accounts = vec![AccountMeta::new(self.out, false)];
        accounts.extend(rest);
        let ixs = [budget(), Instruction { program_id: SPIKE_ID, accounts, data }];
        let msg = Message::new(&ixs, Some(&self.payer.pubkey()));
        let tx = Transaction::new(&[&self.payer], msg, self.svm.latest_blockhash());
        let meta = self.svm.send_transaction(tx).unwrap_or_else(|e| panic!("spike tx failed: {e:?}"));
        self.svm.expire_blockhash();
        println!("CU consumed: {}", meta.compute_units_consumed);
        (meta, self.svm.get_account(&self.out).unwrap().data)
    }
}

fn u64_at(d: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(d[at..at + 8].try_into().unwrap())
}

fn verifier() -> AccountMeta {
    AccountMeta::new_readonly(LEAN_VERIFIER_ID, false)
}

/// Tag 0 data for `key` signing a 119-byte approval message; `corrupt` flips a signature byte.
fn verify_data(key: &FalconKey, corrupt: bool) -> Vec<u8> {
    let msg = approval_message(SPIKE_ID.as_array(), &[3u8; 32], 7, &[4u8; 32]);
    assert_eq!(msg.len(), 119);
    let mut sig = key.sign(&msg);
    if corrupt {
        sig[300] ^= 0x01;
    }
    let prepared = Falcon512Pubkey::<false>::try_from_slice(&key.pk).unwrap().try_prepare_pubkey().unwrap();
    let mut d = vec![0u8];
    d.extend_from_slice(prepared.as_bytes());
    d.extend_from_slice(&sig);
    d.extend_from_slice(&msg);
    assert_eq!(d.len(), 1 + 1024 + 666 + 119);
    d
}

#[test]
fn verify_cpi_real_signature_returns_1() {
    let Some(mut s) = spike() else { return };
    let (_, out) = s.run(verify_data(&FalconKey::generate(), false), vec![verifier()]);
    assert_eq!(u64_at(&out, 0), 1, "return data length");
    assert_eq!(out[8..40], LEAN_VERIFIER_ID.to_bytes(), "return data program id");
    assert_eq!(out[40], 1, "verdict");
}

#[test]
fn verify_cpi_corrupted_signature_returns_0() {
    let Some(mut s) = spike() else { return };
    let (_, out) = s.run(verify_data(&FalconKey::generate(), true), vec![verifier()]);
    assert_eq!(u64_at(&out, 0), 1, "return data length");
    assert_eq!(out[8..40], LEAN_VERIFIER_ID.to_bytes(), "return data program id");
    assert_eq!(out[40], 0, "verdict");
}

#[test]
fn prepare_cpi_returns_the_1024_byte_key() {
    let Some(mut s) = spike() else { return };
    let key = FalconKey::generate();
    let mut d = vec![1u8];
    d.extend_from_slice(&key.pk);
    let (_, out) = s.run(d, vec![verifier()]);
    let prepared = Falcon512Pubkey::<false>::try_from_slice(&key.pk).unwrap().try_prepare_pubkey().unwrap();
    assert_eq!(u64_at(&out, 0), 1024, "return data length");
    assert_eq!(out[8..40], LEAN_VERIFIER_ID.to_bytes(), "return data program id");
    assert_eq!(out[40..1064], prepared.as_bytes()[..], "prepared key");
}

#[test]
fn prepare_cpi_bad_header_returns_nothing() {
    let Some(mut s) = spike() else { return };
    let mut raw = FalconKey::generate().pk;
    raw[0] = 0x0a;
    let mut d = vec![1u8];
    d.extend_from_slice(&raw);
    let (_, out) = s.run(d, vec![verifier()]);
    assert_eq!(u64_at(&out, 0), 0, "return data length");
}

#[test]
fn four_seed_pda_signer_is_accepted_by_the_system_program() {
    let Some(mut s) = spike() else { return };
    let k = Pubkey::new_unique();
    let id = [0x42u8; 32];
    let (pda, bump) = Pubkey::find_program_address(&[b"bunker", k.as_ref(), &id], &SPIKE_ID);
    s.svm.airdrop(&pda, 1_000_000_000).unwrap();
    assert_eq!(s.svm.get_account(&pda).unwrap().owner, solana_sdk_ids::system_program::ID);
    let mut d = vec![2u8];
    d.extend_from_slice(k.as_ref());
    d.extend_from_slice(&id);
    d.push(bump);
    let (_, out) = s.run(
        d,
        vec![AccountMeta::new(pda, false), AccountMeta::new_readonly(solana_sdk_ids::system_program::ID, false)],
    );
    assert_eq!(u64_at(&out, 0), 0, "create_program_address rc");
    assert_eq!(out[8..40], pda.to_bytes(), "derived address");
    assert_eq!(s.svm.get_account(&pda).unwrap().owner, SPIKE_ID, "PDA-signed Assign took effect");
}

#[test]
fn duplicate_account_resolves_to_the_original() {
    let Some(mut s) = spike() else { return };
    let x = Pubkey::new_unique();
    s.svm.airdrop(&x, 123_456_789).unwrap();
    let (_, out) =
        s.run(vec![3u8], vec![AccountMeta::new_readonly(x, false), AccountMeta::new_readonly(x, false)]);
    assert_eq!(u64_at(&out, 0), 123_456_789, "lamports read through the dup");
    assert_eq!(out[8..40], x.to_bytes(), "key read through the dup");
    assert_eq!(out[40], 1, "dup resolved to the original view");
}
