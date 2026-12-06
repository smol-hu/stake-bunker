//! Propose (tag 3) and Approve (tag 4). The authority is a Falcon-512 signature from the
//! key in the named slot over `approval_message(program_id, bunker, nonce, action_hash)` at
//! the bunker's current nonce; no Solana signer is needed. Neither instruction moves the
//! nonce: only executions do (see execute.rs).

use pinocchio::{error::ProgramError, AccountView, Address, ProgramResult};
use solana_falcon512::{Falcon512PreparedPubkey, Falcon512Signature, FALCON_512_SIGNATURE_LEN};
use stake_bunker_core::approval_message;

use crate::{
    error::BunkerError,
    state::{Bunker, MAX_KEYS},
};

type Sig = [u8; FALCON_512_SIGNATURE_LEN];

/// Check that `sig` is a valid signature by the key stored in slot `index` over this
/// bunker's approval message for `action_hash` at `nonce`.
/// Out of line to keep the verifier's stack frames separate from the callers'.
#[inline(never)]
pub(crate) fn verify_slot(
    program_id: &Address,
    bunker_addr: &Address,
    b: &Bunker,
    index: usize,
    nonce: u64,
    action_hash: &[u8; 32],
    sig: &Sig,
) -> Result<(), ProgramError> {
    let msg = approval_message(program_id.as_array(), bunker_addr.as_array(), nonce, action_hash);
    // Zero-copy view of the stored prepared key (2-byte aligned: offset 112 + 1024 * i).
    let pk = Falcon512PreparedPubkey::<false>::try_from_slice(&b.keys[index])
        .map_err(|_| ProgramError::InvalidAccountData)?;
    if !Falcon512Signature::from_ref(sig).verify_with_prepared(&msg, pk) {
        return Err(BunkerError::BadSignature.into());
    }
    Ok(())
}

/// Ownership/writability, then the data view: layout, PDA address, finalized.
pub(crate) fn load<'a>(
    program_id: &Address,
    bunker_addr: &Address,
    data: &'a mut [u8],
) -> Result<&'a mut Bunker, ProgramError> {
    let b = Bunker::from_bytes_mut(data)?;
    if bunker_addr != &b.expected_address(program_id) {
        return Err(BunkerError::AccountMismatch.into());
    }
    if !b.is_finalized() {
        return Err(BunkerError::NotFinalized.into());
    }
    Ok(b)
}

pub(crate) fn check_account(program_id: &Address, bunker: &AccountView) -> Result<(), ProgramError> {
    if !bunker.is_writable() {
        return Err(ProgramError::InvalidArgument);
    }
    if !bunker.owned_by(program_id) {
        return Err(ProgramError::IllegalOwner);
    }
    Ok(())
}

pub(crate) fn key_index(b: &Bunker, raw: u8) -> Result<usize, ProgramError> {
    let i = raw as usize;
    if i >= MAX_KEYS || i >= b.key_count as usize || b.key_present & (1 << i) == 0 {
        return Err(BunkerError::KeyIndexOutOfRange.into());
    }
    Ok(i)
}

/// accounts: bunker(w)
/// data: action_hash[32] key_index:u8 sig[666]
pub fn propose(program_id: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [bunker, ..] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if data.len() != 32 + 1 + FALCON_512_SIGNATURE_LEN {
        return Err(ProgramError::InvalidInstructionData);
    }
    let action_hash: &[u8; 32] = data[..32].try_into().unwrap();
    let sig: &Sig = data[33..].try_into().unwrap();

    check_account(program_id, bunker)?;
    let bunker_addr = *bunker.address();
    let mut buf = bunker.try_borrow_mut()?;
    let b = load(program_id, &bunker_addr, &mut buf)?;
    let index = key_index(b, data[32])?;

    // Execution nonce: every signature is over the CURRENT nonce N, and only an execution
    // (Execute / ExecuteWithSigs) moves N. A Propose for the hash that is already pending adds
    // the proposer's approval; any other hash replaces the pending proposal. So a single key
    // can flip the pending proposal but cannot invalidate signatures collected at N.
    let n = b.nonce();
    let same = b.pending == 1 && b.pending_hash == *action_hash;
    if same && b.approvals & (1 << index) != 0 {
        return Err(BunkerError::AlreadyApproved.into());
    }
    verify_slot(program_id, &bunker_addr, b, index, n, action_hash, sig)?;

    if same {
        b.approvals |= 1 << index;
    } else {
        b.pending = 1;
        b.pending_hash = *action_hash;
        b.approvals = 1 << index;
    }
    // Kept for the layout: while a proposal is pending, proposal_nonce == nonce.
    b.set_proposal_nonce(n);
    Ok(())
}

/// accounts: bunker(w)
/// data: key_index:u8 sig[666]
pub fn approve(program_id: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [bunker, ..] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if data.len() != 1 + FALCON_512_SIGNATURE_LEN {
        return Err(ProgramError::InvalidInstructionData);
    }
    let sig: &Sig = data[1..].try_into().unwrap();

    check_account(program_id, bunker)?;
    let bunker_addr = *bunker.address();
    let mut buf = bunker.try_borrow_mut()?;
    let b = load(program_id, &bunker_addr, &mut buf)?;
    if b.pending != 1 {
        return Err(BunkerError::NoPending.into());
    }
    let index = key_index(b, data[0])?;
    if b.approvals & (1 << index) != 0 {
        return Err(BunkerError::AlreadyApproved.into());
    }

    let hash = b.pending_hash;
    let n = b.nonce();
    verify_slot(program_id, &bunker_addr, b, index, n, &hash, sig)?;

    b.approvals |= 1 << index;
    Ok(())
}
