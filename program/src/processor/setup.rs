//! Setup phase: InitBunker (tag 0), AddKey (tag 1), Finalize (tag 2).

use pinocchio::{
    cpi::{invoke_signed, Seed, Signer},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    sysvars::{rent::Rent, Sysvar},
    AccountView, Address, ProgramResult,
};
use solana_falcon512::Falcon512Pubkey;
use stake_bunker_core::RAW_PUBKEY_LEN;

use crate::{
    error::BunkerError,
    state::{Bunker, BUNKER_SEED, DISCRIMINATOR, MAX_KEYS},
};

const SYSTEM_PROGRAM: Address = Address::new_from_array([0u8; 32]);
const PUBKEY_HEADER: u8 = 0x09;

fn find_bump(initializer: &[u8; 32], bunker_id: &[u8; 32], program_id: &Address) -> u8 {
    #[cfg(target_os = "solana")]
    {
        Address::find_program_address(&[BUNKER_SEED, initializer, bunker_id], program_id).1
    }
    #[cfg(not(target_os = "solana"))]
    {
        let _ = (initializer, bunker_id, program_id);
        unimplemented!("PDA search only runs on-chain")
    }
}

/// accounts: payer(s,w), initializer(s), bunker(w), system program
/// data: bunker_id[32] threshold:u8 key_count:u8
pub fn init_bunker(program_id: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [payer, initializer, bunker, system, ..] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if data.len() != 34 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let bunker_id: [u8; 32] = data[..32].try_into().unwrap();
    let (threshold, key_count) = (data[32], data[33]);

    if !payer.is_signer() || !payer.is_writable() || !initializer.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !bunker.is_writable() {
        return Err(ProgramError::InvalidArgument);
    }
    if system.address() != &SYSTEM_PROGRAM {
        return Err(ProgramError::IncorrectProgramId);
    }
    if key_count == 0 || key_count as usize > MAX_KEYS || threshold == 0 || threshold > key_count {
        return Err(BunkerError::BadThreshold.into());
    }

    let init_key = *initializer.address().as_array();
    let bump = find_bump(&init_key, &bunker_id, program_id);
    let bump_seed = [bump];
    let seeds = [Seed::from(BUNKER_SEED), Seed::from(&init_key), Seed::from(&bunker_id), Seed::from(&bump_seed)];
    let signer = Signer::from(&seeds);

    // The address is fully determined by the id: reject anything else.
    let expected = Address::derive_address(&[BUNKER_SEED, &init_key, &bunker_id], Some(bump), program_id);
    if bunker.address() != &expected {
        return Err(BunkerError::AccountMismatch.into());
    }
    // Never re-initialise: an account we already own (or that holds data) is taken.
    if bunker.owned_by(program_id) || bunker.data_len() != 0 {
        return Err(ProgramError::AccountAlreadyInitialized);
    }
    if !bunker.owned_by(&SYSTEM_PROGRAM) {
        return Err(ProgramError::IllegalOwner);
    }

    let need = Rent::get()?.try_minimum_balance(Bunker::LEN)?;
    let have = bunker.lamports();
    let space = Bunker::LEN as u64;
    if have == 0 {
        // CreateAccount { lamports, space, owner }
        let mut ix = [0u8; 52];
        ix[4..12].copy_from_slice(&need.to_le_bytes());
        ix[12..20].copy_from_slice(&space.to_le_bytes());
        ix[20..52].copy_from_slice(program_id.as_array());
        let metas = [InstructionAccount::writable_signer(payer.address()), InstructionAccount::writable_signer(bunker.address())];
        let view = InstructionView { program_id: &SYSTEM_PROGRAM, data: &ix, accounts: &metas };
        invoke_signed(&view, &[&*payer, &*bunker], &[signer])?;
    } else {
        // Someone pre-funded the PDA address. CreateAccount would fail, so top up,
        // allocate and assign instead (otherwise a 1-lamport transfer blocks setup).
        if have < need {
            let mut ix = [0u8; 12];
            ix[0] = 2;
            ix[4..12].copy_from_slice(&(need - have).to_le_bytes());
            let metas = [InstructionAccount::writable_signer(payer.address()), InstructionAccount::writable(bunker.address())];
            let view = InstructionView { program_id: &SYSTEM_PROGRAM, data: &ix, accounts: &metas };
            invoke_signed(&view, &[&*payer, &*bunker], &[])?;
        }
        let mut ix = [0u8; 12];
        ix[0] = 8;
        ix[4..12].copy_from_slice(&space.to_le_bytes());
        let metas = [InstructionAccount::writable_signer(bunker.address())];
        let view = InstructionView { program_id: &SYSTEM_PROGRAM, data: &ix, accounts: &metas };
        invoke_signed(&view, &[&*bunker], &[signer.clone()])?;

        let mut ix = [0u8; 36];
        ix[0] = 1;
        ix[4..36].copy_from_slice(program_id.as_array());
        let view = InstructionView { program_id: &SYSTEM_PROGRAM, data: &ix, accounts: &metas };
        invoke_signed(&view, &[&*bunker], &[signer])?;
    }

    let mut buf = bunker.try_borrow_mut()?;
    let b = Bunker::from_zeroed_mut(&mut buf)?;
    b.discriminator = DISCRIMINATOR;
    b.bump = bump;
    b.threshold = threshold;
    b.key_count = key_count;
    b.initializer = init_key;
    b.bunker_id = bunker_id;
    Ok(())
}

/// Shared by AddKey/Finalize (initializer(s), bunker(w)): signer/writable flags and ownership.
fn check_setup_flags(
    program_id: &Address,
    initializer: &AccountView,
    bunker: &AccountView,
) -> Result<(), ProgramError> {
    if !initializer.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !bunker.is_writable() {
        return Err(ProgramError::InvalidArgument);
    }
    if !bunker.owned_by(program_id) {
        return Err(ProgramError::IllegalOwner);
    }
    Ok(())
}

/// Second half, once the data is borrowed: discriminator, PDA address, initializer, phase.
fn load_setup_bunker<'a>(
    program_id: &Address,
    initializer: &Address,
    bunker: &Address,
    data: &'a mut [u8],
) -> Result<&'a mut Bunker, ProgramError> {
    let b = Bunker::from_bytes_mut(data)?;
    if bunker != &b.expected_address(program_id) {
        return Err(BunkerError::AccountMismatch.into());
    }
    if &b.initializer != initializer.as_array() {
        return Err(ProgramError::IncorrectAuthority);
    }
    if b.is_finalized() {
        return Err(BunkerError::AlreadyFinalized.into());
    }
    Ok(b)
}

/// Decode + NTT a raw key into its 1024-byte prepared form. Kept out of line: the
/// intermediate buffers would otherwise overflow the 4 KiB SBF stack frame of `add_key`.
#[inline(never)]
fn prepare_into(raw: &[u8], out: &mut [u8; 1024]) -> Result<(), ProgramError> {
    let pk = Falcon512Pubkey::<false>::try_from_slice(raw).map_err(|_| BunkerError::BadPubkey)?;
    let prepared = pk.try_prepare_pubkey().map_err(|_| BunkerError::BadPubkey)?;
    *out = *prepared.as_bytes();
    Ok(())
}

/// accounts: initializer(s), bunker(w)
/// data: index:u8 raw_pk[897]
pub fn add_key(program_id: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [initializer, bunker, ..] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if data.len() != 1 + RAW_PUBKEY_LEN {
        return Err(ProgramError::InvalidInstructionData);
    }
    let index = data[0] as usize;
    let raw = &data[1..];

    check_setup_flags(program_id, initializer, bunker)?;
    let (init_addr, bunker_addr) = (*initializer.address(), *bunker.address());
    let mut buf = bunker.try_borrow_mut()?;
    let b = load_setup_bunker(program_id, &init_addr, &bunker_addr, &mut buf)?;

    check_key_index(b, index)?;
    if b.key_present & (1 << index) != 0 {
        return Err(BunkerError::KeySlotFilled.into());
    }
    install_key(b, index, raw)?;
    b.key_present |= 1 << index;
    Ok(())
}

/// `index` must name a slot of this bunker (`< key_count`).
pub(crate) fn check_key_index(b: &Bunker, index: usize) -> Result<(), ProgramError> {
    if index >= b.key_count as usize {
        return Err(BunkerError::KeyIndexOutOfRange.into());
    }
    Ok(())
}

/// Validate a raw key (header, encoding), prepare it into slot `index`, and reject it if
/// it equals any OTHER present slot. Shared by AddKey and Execute(ReplaceKey), so both
/// accept exactly the same keys. Does not touch `key_present`. `index` must already have
/// passed `check_key_index`.
///
/// Prepares straight into the slot. A failure aborts the instruction and the runtime
/// reverts the write, so a rejected key never persists.
pub(crate) fn install_key(b: &mut Bunker, index: usize, raw: &[u8]) -> Result<(), ProgramError> {
    if raw[0] != PUBKEY_HEADER {
        return Err(BunkerError::BadPubkey.into());
    }
    prepare_into(raw, &mut b.keys[index])?;
    for (i, slot) in b.keys.iter().enumerate() {
        if i != index && b.key_present & (1 << i) != 0 && slot == &b.keys[index] {
            return Err(BunkerError::DuplicateKey.into());
        }
    }
    Ok(())
}

/// accounts: initializer(s), bunker(w); no data
pub fn finalize(program_id: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [initializer, bunker, ..] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if !data.is_empty() {
        return Err(ProgramError::InvalidInstructionData);
    }
    check_setup_flags(program_id, initializer, bunker)?;
    let (init_addr, bunker_addr) = (*initializer.address(), *bunker.address());
    let mut buf = bunker.try_borrow_mut()?;
    let b = load_setup_bunker(program_id, &init_addr, &bunker_addr, &mut buf)?;

    if b.key_count == 0
        || b.key_count as usize > MAX_KEYS
        || b.threshold == 0
        || b.threshold > b.key_count
    {
        return Err(BunkerError::BadThreshold.into());
    }
    let all = (1u8 << b.key_count) - 1;
    if b.key_present & all != all {
        return Err(BunkerError::MissingKeys.into());
    }
    b.finalized = 1;
    Ok(())
}
