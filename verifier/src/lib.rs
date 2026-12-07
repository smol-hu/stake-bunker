//! `falcon-verify`: a stateless Falcon-512 verifier for callers that cannot verify Falcon
//! themselves (the Lean bunker). It reads no accounts and answers through return data.
//!
//! * tag 0 Prepare: `[0] || raw_pk[897]` -> return data = the 1024-byte prepared key, or no
//!   return data when the raw key is rejected (bad header or bad encoding).
//! * tag 1 Verify: `[1] || prepared_pk[1024] || sig[666] || msg[..]` -> return data `[1]`
//!   when the signature is valid, `[0]` otherwise (including an unusable prepared key).
//!
//! Any other input (empty, unknown tag, wrong length) fails with `InvalidInstructionData`.

use pinocchio::{cpi::set_return_data, error::ProgramError, AccountView, Address, ProgramResult};
use solana_falcon512::{
    Falcon512PreparedPubkey, Falcon512Pubkey, Falcon512Signature, FALCON_512_PREPARED_PUBKEY_LEN,
    FALCON_512_PUBKEY_LEN, FALCON_512_SIGNATURE_LEN,
};

pinocchio::entrypoint!(process_instruction);

const TAG_PREPARE: u8 = 0;
const TAG_VERIFY: u8 = 1;
const PK: usize = FALCON_512_PREPARED_PUBKEY_LEN;
const SIG: usize = FALCON_512_SIGNATURE_LEN;

/// 2-byte alignment is required to view the prepared key in place; instruction data has none.
#[repr(align(8))]
struct Aligned([u8; PK]);

pub fn process_instruction(
    _program_id: &Address,
    _accounts: &mut [AccountView],
    instruction_data: &[u8],
) -> ProgramResult {
    match instruction_data.split_first() {
        Some((&TAG_PREPARE, raw)) if raw.len() == FALCON_512_PUBKEY_LEN => prepare(raw),
        Some((&TAG_VERIFY, rest)) if rest.len() >= PK + SIG => verify(rest),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}

#[inline(never)]
fn prepare(raw: &[u8]) -> ProgramResult {
    let prepared = Falcon512Pubkey::<false>::try_from_slice(raw)
        .and_then(|pk| pk.try_prepare_pubkey());
    if let Ok(prepared) = prepared {
        set_return_data(prepared.as_bytes());
    }
    Ok(())
}

#[inline(never)]
fn verify(rest: &[u8]) -> ProgramResult {
    let (pk_bytes, rest) = rest.split_at(PK);
    let (sig, msg) = rest.split_at(SIG);
    let mut pk_buf = Aligned([0u8; PK]);
    pk_buf.0.copy_from_slice(pk_bytes);
    let ok = match Falcon512PreparedPubkey::<false>::try_from_slice(&pk_buf.0) {
        Ok(pk) => Falcon512Signature::try_from_slice(sig)
            .map(|s| s.verify_with_prepared(msg, pk))
            .unwrap_or(false),
        Err(_) => false,
    };
    set_return_data(&[ok as u8]);
    Ok(())
}
