//! The Bunker account: fixed-size, zero-copy, little-endian, alignment 1.
//!
//! Byte offsets (total `LEN` = 3192):
//!
//! | offset | size | field |
//! |---|---|---|
//! | 0    | 1    | `discriminator` (= 1) |
//! | 1    | 1    | `bump` |
//! | 2    | 1    | `finalized` (0/1) |
//! | 3    | 1    | `threshold` |
//! | 4    | 1    | `key_count` |
//! | 5    | 1    | `key_present` (bitmap, bit i = key slot i filled) |
//! | 6    | 1    | `pending` (0/1) |
//! | 7    | 1    | `approvals` (bitmap, bit i = key i approved the pending hash) |
//! | 8    | 32   | `initializer` |
//! | 40   | 32   | `bunker_id` (PDA seeds `[b"bunker", initializer, bunker_id, bump]`) |
//! | 72   | 8    | `nonce` (u64 LE) |
//! | 80   | 32   | `pending_hash` |
//! | 112  | 3072 | `keys`: 3 x 1024-byte prepared Falcon-512 pubkeys |
//! | 3184 | 8    | `proposal_nonce` (u64 LE): nonce the pending proposal was signed at (always equal to `nonce` while pending; kept for the layout) |
//!
//! `keys` starts at an even offset (112), and account data is 8-byte aligned, so each
//! slot can be borrowed as a `Falcon512PreparedPubkey` without copying.

use pinocchio::{error::ProgramError, Address};

pub const DISCRIMINATOR: u8 = 1;
pub const MAX_KEYS: usize = 3;
pub const PREPARED_KEY_LEN: usize = 1024;
/// PDA seeds are `[b"bunker", initializer, bunker_id, bump]`. Binding the initializer
/// means nobody can front-run or squat someone else's bunker id: a different signer
/// derives a different address (which is also the stake custodian).
pub const BUNKER_SEED: &[u8] = b"bunker";

#[repr(C)]
pub struct Bunker {
    pub discriminator: u8,
    pub bump: u8,
    pub finalized: u8,
    pub threshold: u8,
    pub key_count: u8,
    pub key_present: u8,
    pub pending: u8,
    pub approvals: u8,
    pub initializer: [u8; 32],
    pub bunker_id: [u8; 32],
    nonce: [u8; 8],
    pub pending_hash: [u8; 32],
    pub keys: [[u8; PREPARED_KEY_LEN]; MAX_KEYS],
    proposal_nonce: [u8; 8],
}

impl Bunker {
    pub const LEN: usize = 3192;

    pub fn nonce(&self) -> u64 {
        u64::from_le_bytes(self.nonce)
    }

    pub fn set_nonce(&mut self, n: u64) {
        self.nonce = n.to_le_bytes();
    }

    pub fn proposal_nonce(&self) -> u64 {
        u64::from_le_bytes(self.proposal_nonce)
    }

    pub fn set_proposal_nonce(&mut self, n: u64) {
        self.proposal_nonce = n.to_le_bytes();
    }

    pub fn is_finalized(&self) -> bool {
        self.finalized == 1
    }

    /// Validate length and discriminator and view an account's data. The caller
    /// must already have checked that the account is owned by this program.
    pub fn from_bytes(data: &[u8]) -> Result<&Bunker, ProgramError> {
        if data.len() != Self::LEN || data[0] != DISCRIMINATOR {
            return Err(ProgramError::InvalidAccountData);
        }
        // SAFETY: length checked, `Bunker` is `repr(C)`, align 1 and made only of bytes.
        Ok(unsafe { &*(data.as_ptr() as *const Bunker) })
    }

    pub fn from_bytes_mut(data: &mut [u8]) -> Result<&mut Bunker, ProgramError> {
        if data.len() != Self::LEN || data[0] != DISCRIMINATOR {
            return Err(ProgramError::InvalidAccountData);
        }
        // SAFETY: as in `from_bytes`; exclusive borrow of `data`.
        Ok(unsafe { &mut *(data.as_mut_ptr() as *mut Bunker) })
    }

    /// View a freshly created (all zero, not yet initialised) account.
    pub fn from_zeroed_mut(data: &mut [u8]) -> Result<&mut Bunker, ProgramError> {
        if data.len() != Self::LEN || data.iter().any(|b| *b != 0) {
            return Err(ProgramError::InvalidAccountData);
        }
        // SAFETY: as in `from_bytes_mut`.
        Ok(unsafe { &mut *(data.as_mut_ptr() as *mut Bunker) })
    }

    /// The PDA this bunker must live at (uses the stored bump; cheap, no curve check).
    pub fn expected_address(&self, program_id: &Address) -> Address {
        Address::derive_address(
            &[BUNKER_SEED, &self.initializer, &self.bunker_id],
            Some(self.bump),
            program_id,
        )
    }
}

const _: () = assert!(core::mem::size_of::<Bunker>() == Bunker::LEN);
const _: () = assert!(core::mem::align_of::<Bunker>() == 1);
const _: () = assert!(core::mem::offset_of!(Bunker, initializer) == 8);
const _: () = assert!(core::mem::offset_of!(Bunker, bunker_id) == 40);
const _: () = assert!(core::mem::offset_of!(Bunker, nonce) == 72);
const _: () = assert!(core::mem::offset_of!(Bunker, pending_hash) == 80);
const _: () = assert!(core::mem::offset_of!(Bunker, keys) == 112);
const _: () = assert!(core::mem::offset_of!(Bunker, proposal_nonce) == 3184);
