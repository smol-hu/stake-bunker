//! Execute (tag 5) and ExecuteWithSigs (tag 6): run an authorized action.
//! Tag 5 needs a pending proposal with enough approvals; tag 6 carries the signatures itself.
//! Both share `apply_local` / `run_stake_action`.
//!
//! Execute: run the approved action. Authority = at least `threshold` approvals
//! of the pending hash, and the supplied bytes hashing to exactly that hash.
//!
//! Execution nonce: both paths consume the nonce (N -> N + 1) on success, and they are the
//! only instructions that move it. Every signature is made at N, so one execution kills all
//! signatures made at N (no replay, no double execution).
//!
//! Key operations (ReplaceKey, SetThreshold) change the bunker itself. Stake actions
//! (Withdraw, AuthorizeWithdrawer, SetLockup) CPI into the native stake program with the
//! bunker PDA signing as the stake account's lockup custodian.
//!
//! The wire format of an action is defined by `stake_bunker_core::Action`. Actions are
//! parsed straight from the instruction data by tag with exact lengths, never decoded
//! into an `Action` value, so the ~900-byte enum is not copied through the 4 KiB SBF
//! stack frame. Every value the CPI uses (stake account, recipient, lamports, new
//! withdrawer, lockup fields) comes from those hashed bytes.
//!
//! Accounts are strict per action: exactly the listed accounts, fewer is
//! `NotEnoughAccountKeys`, more is `InvalidAccountData`.

use core::cmp::Ordering;

use pinocchio::{
    cpi::{invoke_signed, Seed, Signer},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    sysvars::clock::CLOCK_ID,
    AccountView, Address, ProgramResult,
};
use solana_falcon512::FALCON_512_SIGNATURE_LEN;
use stake_bunker_core::{
    action_hash, stake_ix, RAW_PUBKEY_LEN, TAG_AUTHORIZE_WITHDRAWER, TAG_REPLACE_KEY,
    TAG_SET_LOCKUP, TAG_SET_THRESHOLD, TAG_WITHDRAW,
};

use crate::{
    error::BunkerError,
    processor::{
        setup::{check_key_index, install_key},
        vote::{check_account, key_index, load, verify_slot},
    },
    state::{Bunker, BUNKER_SEED},
};

/// One `[key_index:u8 sig[666]]` entry of ExecuteWithSigs.
const SIG_ENTRY_LEN: usize = 1 + FALCON_512_SIGNATURE_LEN;

/// `Stake11111111111111111111111111111111111111`
pub const STAKE_PROGRAM_ID: Address = Address::new_from_array([
    6, 161, 216, 23, 145, 55, 84, 42, 152, 52, 55, 189, 254, 42, 122, 178, 85, 127, 83, 92, 138,
    120, 114, 43, 104, 164, 157, 192, 0, 0, 0, 0,
]);

/// `SysvarStakeHistory1111111111111111111111111`
pub const STAKE_HISTORY_ID: Address = Address::new_from_array([
    6, 167, 213, 23, 25, 53, 132, 208, 254, 237, 155, 179, 67, 29, 19, 32, 107, 229, 68, 40, 27,
    87, 184, 86, 108, 197, 55, 95, 244, 0, 0, 0,
]);

/// accounts: bunker(w), then per action:
/// - Withdraw: stake(w), recipient(w), clock, stake_history, withdrawer(s), stake_program
/// - AuthorizeWithdrawer: stake(w), clock, withdrawer(s), stake_program
/// - SetLockup: stake(w), stake_program
/// - ReplaceKey / SetThreshold: none
///
/// data: the raw encoded action
pub fn execute(program_id: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let Some((bunker, rest)) = accounts.split_first_mut() else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    check_account(program_id, bunker)?;
    let bunker_addr = *bunker.address();

    let custody = {
        let mut buf = bunker.try_borrow_mut()?;
        let b = load(program_id, &bunker_addr, &mut buf)?;

        if b.pending != 1 {
            return Err(BunkerError::NoPending.into());
        }
        // Only bits of present slots count (belt and braces: Propose/Approve already
        // refuse absent slots).
        let valid = b.approvals & b.key_present & ((1u8 << b.key_count) - 1);
        if valid.count_ones() < b.threshold as u32 {
            return Err(BunkerError::InsufficientApprovals.into());
        }
        if action_hash(data) != b.pending_hash {
            return Err(BunkerError::HashMismatch.into());
        }
        let next = b.nonce().checked_add(1).ok_or(ProgramError::ArithmeticOverflow)?;

        apply_local(b, rest, data)?;

        // Consume the nonce (every signature made at it is now dead) and clear the proposal,
        // before any CPI. Any later failure (account checks, the stake program) reverts the
        // whole transaction, including this.
        b.set_nonce(next);
        b.pending = 0;
        b.approvals = 0;
        Custody::of(b)
    };

    // The bunker's data borrow is released: the stake program receives the bunker as the
    // (read-only) custodian signer.
    run_stake_action(&custody, bunker, rest, data)
}

/// accounts: bunker(w), then the action's accounts exactly as for Execute
/// data: `count:u8  [key_index:u8 sig[666]] x count  action_bytes...`
///
/// One-shot: no earlier Propose/Approve. At least `threshold` distinct key holders sign
/// `approval_message(program_id, bunker, nonce, sha256(action_bytes))` for the CURRENT
/// nonce N, in this very instruction. On success the nonce becomes N + 1 (every signature
/// made at N is spent) and any pending proposal is cleared. Propose/Approve never move the
/// nonce, so no single key holder can invalidate the collected signatures first. The
/// signatures are borrowed from the instruction data, never copied (the 4 KiB SBF frame).
pub fn execute_with_sigs(
    program_id: &Address,
    accounts: &mut [AccountView],
    data: &[u8],
) -> ProgramResult {
    let Some((bunker, rest)) = accounts.split_first_mut() else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    check_account(program_id, bunker)?;
    let bunker_addr = *bunker.address();

    let (&count, body) = data.split_first().ok_or(ProgramError::InvalidInstructionData)?;
    let count = count as usize;
    let (sigs, action) = body
        .split_at_checked(count * SIG_ENTRY_LEN)
        .ok_or(ProgramError::InvalidInstructionData)?;

    let custody = {
        let mut buf = bunker.try_borrow_mut()?;
        let b = load(program_id, &bunker_addr, &mut buf)?;

        if count > b.key_count as usize {
            return Err(ProgramError::InvalidInstructionData);
        }
        if count < b.threshold as usize {
            return Err(BunkerError::InsufficientApprovals.into());
        }
        let hash = action_hash(action);
        let nonce = b.nonce();
        let next = nonce.checked_add(1).ok_or(ProgramError::ArithmeticOverflow)?;

        // Every entry must name a distinct, present slot and carry a valid signature, so
        // `count >= threshold` entries means at least `threshold` distinct holders signed.
        let mut seen = 0u8;
        for entry in sigs.chunks_exact(SIG_ENTRY_LEN) {
            let index = key_index(b, entry[0])?;
            if seen & (1 << index) != 0 {
                return Err(BunkerError::AlreadyApproved.into());
            }
            seen |= 1 << index;
            let sig = entry[1..].try_into().map_err(|_| ProgramError::InvalidInstructionData)?;
            verify_slot(program_id, &bunker_addr, b, index, nonce, &hash, sig)?;
        }

        apply_local(b, rest, action)?;

        b.set_nonce(next);
        b.pending = 0;
        b.approvals = 0;
        Custody::of(b)
    };

    run_stake_action(&custody, &*bunker, &*rest, action)
}

/// Authorized by the caller: validate the action tag and run what changes the bunker
/// itself (ReplaceKey, SetThreshold). Stake actions are only recognised here; their CPI
/// runs in `run_stake_action` once the bunker's data borrow is released.
fn apply_local(b: &mut Bunker, rest: &[AccountView], data: &[u8]) -> Result<(), ProgramError> {
    match data.split_first() {
        Some((&TAG_REPLACE_KEY, body)) => {
            exact::<0>(rest)?;
            replace_key(b, body)
        }
        Some((&TAG_SET_THRESHOLD, body)) => {
            exact::<0>(rest)?;
            set_threshold(b, body)
        }
        Some((&(TAG_WITHDRAW | TAG_AUTHORIZE_WITHDRAWER | TAG_SET_LOCKUP), _)) => Ok(()),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}

/// The stake CPIs (the key operations were already done by `apply_local`).
fn run_stake_action(
    custody: &Custody,
    bunker: &AccountView,
    rest: &[AccountView],
    data: &[u8],
) -> ProgramResult {
    match data.split_first() {
        Some((&TAG_WITHDRAW, body)) => withdraw(custody, bunker, rest, body),
        Some((&TAG_AUTHORIZE_WITHDRAWER, body)) => authorize_withdrawer(custody, bunker, rest, body),
        Some((&TAG_SET_LOCKUP, body)) => set_lockup(custody, bunker, rest, body),
        _ => Ok(()),
    }
}

/// The bunker PDA's signer seeds, copied from the STORED fields (the same fields `load`
/// checked the bunker address against, so the signing PDA is exactly this bunker).
struct Custody {
    initializer: [u8; 32],
    bunker_id: [u8; 32],
    bump: [u8; 1],
}

impl Custody {
    fn of(b: &Bunker) -> Self {
        Custody { initializer: b.initializer, bunker_id: b.bunker_id, bump: [b.bump] }
    }

    /// CPI into the stake program with the bunker PDA signing.
    fn invoke<const N: usize>(
        &self,
        metas: &[InstructionAccount; N],
        data: &[u8],
        accounts: &[&AccountView; N],
    ) -> ProgramResult {
        let ix = InstructionView { program_id: &STAKE_PROGRAM_ID, data, accounts: metas };
        let seeds = [
            Seed::from(BUNKER_SEED),
            Seed::from(&self.initializer),
            Seed::from(&self.bunker_id),
            Seed::from(&self.bump),
        ];
        invoke_signed(&ix, accounts, &[Signer::from(&seeds)])
    }
}

/// Exactly `N` accounts after the bunker.
fn exact<const N: usize>(rest: &[AccountView]) -> Result<&[AccountView; N], ProgramError> {
    match rest.len().cmp(&N) {
        Ordering::Less => Err(ProgramError::NotEnoughAccountKeys),
        Ordering::Greater => Err(ProgramError::InvalidAccountData),
        Ordering::Equal => rest.try_into().map_err(|_| ProgramError::InvalidAccountData),
    }
}

/// `account` must be the one the action names (`AccountMismatch`) and writable.
fn check_named_writable(account: &AccountView, named: &[u8]) -> Result<(), ProgramError> {
    if account.address().as_array()[..] != *named {
        return Err(BunkerError::AccountMismatch.into());
    }
    if !account.is_writable() {
        return Err(ProgramError::InvalidArgument);
    }
    Ok(())
}

fn check_sysvar(account: &AccountView, id: &Address) -> Result<(), ProgramError> {
    if account.address() != id {
        return Err(ProgramError::InvalidArgument);
    }
    Ok(())
}

fn check_stake_program(account: &AccountView) -> Result<(), ProgramError> {
    if account.address() != &STAKE_PROGRAM_ID {
        return Err(ProgramError::IncorrectProgramId);
    }
    Ok(())
}

/// The withdrawer's signature is only passed through: it must already sign this
/// instruction (the stake program then checks it is the stake's real withdrawer).
fn check_signer(account: &AccountView) -> Result<(), ProgramError> {
    if !account.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    Ok(())
}

/// Withdraw: `stake[32] recipient[32] lamports:u64`
/// accounts: stake(w), recipient(w), clock, stake_history, withdrawer(s), stake_program
#[inline(never)]
fn withdraw(c: &Custody, bunker: &AccountView, rest: &[AccountView], body: &[u8]) -> ProgramResult {
    let [stake, recipient, clock, history, withdrawer, program] = exact::<6>(rest)?;
    let body: &[u8; 72] = body.try_into().map_err(|_| ProgramError::InvalidInstructionData)?;
    check_named_writable(stake, &body[..32])?;
    check_named_writable(recipient, &body[32..64])?;
    check_sysvar(clock, &CLOCK_ID)?;
    check_sysvar(history, &STAKE_HISTORY_ID)?;
    check_signer(withdrawer)?;
    check_stake_program(program)?;

    let lamports = u64::from_le_bytes(body[64..].try_into().unwrap());
    let data = stake_ix::withdraw_data(lamports);
    let metas = [
        InstructionAccount::writable(stake.address()),
        InstructionAccount::writable(recipient.address()),
        InstructionAccount::readonly(clock.address()),
        InstructionAccount::readonly(history.address()),
        InstructionAccount::readonly_signer(withdrawer.address()),
        InstructionAccount::readonly_signer(bunker.address()),
    ];
    c.invoke(&metas, &data, &[stake, recipient, clock, history, withdrawer, bunker])
}

/// AuthorizeWithdrawer: `stake[32] new_withdrawer[32]`
/// accounts: stake(w), clock, withdrawer(s), stake_program
#[inline(never)]
fn authorize_withdrawer(
    c: &Custody,
    bunker: &AccountView,
    rest: &[AccountView],
    body: &[u8],
) -> ProgramResult {
    let [stake, clock, withdrawer, program] = exact::<4>(rest)?;
    let body: &[u8; 64] = body.try_into().map_err(|_| ProgramError::InvalidInstructionData)?;
    check_named_writable(stake, &body[..32])?;
    // Refuse to make the bunker the withdraw authority: the stake program accepts the
    // custodian's signature as the withdrawer's when they are the same key, so the quorum
    // ALONE would then control the stake and the two-factor property (quorum AND withdraw
    // key) would be lost. (An owner can still do this outside the program; see SPEC I20.)
    if body[32..] == bunker.address().as_array()[..] {
        return Err(BunkerError::WithdrawerIsBunker.into());
    }
    check_sysvar(clock, &CLOCK_ID)?;
    check_signer(withdrawer)?;
    check_stake_program(program)?;

    let data = stake_ix::authorize_withdrawer_data(body[32..].try_into().unwrap());
    let metas = [
        InstructionAccount::writable(stake.address()),
        InstructionAccount::readonly(clock.address()),
        InstructionAccount::readonly_signer(withdrawer.address()),
        InstructionAccount::readonly_signer(bunker.address()),
    ];
    c.invoke(&metas, &data, &[stake, clock, withdrawer, bunker])
}

/// SetLockup: `stake[32] unix_ts:Option<i64> epoch:Option<u64> custodian:Option<[32]>`
/// accounts: stake(w), stake_program. The bunker signs as the current custodian (the
/// stake program only accepts it while the lockup is in force).
#[inline(never)]
fn set_lockup(c: &Custody, bunker: &AccountView, rest: &[AccountView], body: &[u8]) -> ProgramResult {
    let [stake, program] = exact::<2>(rest)?;
    let (named, mut tail) = body.split_at_checked(32).ok_or(ProgramError::InvalidInstructionData)?;
    let unix_ts = take_opt::<8>(&mut tail)?.map(|b| i64::from_le_bytes(*b));
    let epoch = take_opt::<8>(&mut tail)?.map(|b| u64::from_le_bytes(*b));
    let custodian = take_opt::<32>(&mut tail)?;
    if !tail.is_empty() {
        return Err(ProgramError::InvalidInstructionData);
    }
    check_named_writable(stake, named)?;
    check_stake_program(program)?;

    let mut data = [0u8; 55];
    let n = stake_ix::set_lockup_data(unix_ts, epoch, custodian, &mut data);
    let metas = [
        InstructionAccount::writable(stake.address()),
        InstructionAccount::readonly_signer(bunker.address()),
    ];
    c.invoke(&metas, &data[..n], &[stake, bunker])
}

/// `Option<[u8; N]>` as encoded by core: `0` or `1 || N bytes`.
fn take_opt<'a, const N: usize>(b: &mut &'a [u8]) -> Result<Option<&'a [u8; N]>, ProgramError> {
    let (&flag, rest) = b.split_first().ok_or(ProgramError::InvalidInstructionData)?;
    match flag {
        0 => {
            *b = rest;
            Ok(None)
        }
        1 => {
            let (v, rest) = rest.split_at_checked(N).ok_or(ProgramError::InvalidInstructionData)?;
            *b = rest;
            Ok(Some(v.try_into().unwrap()))
        }
        _ => Err(ProgramError::InvalidInstructionData),
    }
}

/// ReplaceKey: `index:u8 raw_pk[897]`
fn replace_key(b: &mut Bunker, rest: &[u8]) -> Result<(), ProgramError> {
    if rest.len() != 1 + RAW_PUBKEY_LEN {
        return Err(ProgramError::InvalidInstructionData);
    }
    let index = rest[0] as usize;
    check_key_index(b, index)?;
    install_key(b, index, &rest[1..])
}

/// SetThreshold: `threshold:u8`, must satisfy `1 <= t <= key_count`.
fn set_threshold(b: &mut Bunker, rest: &[u8]) -> Result<(), ProgramError> {
    let [t] = rest else {
        return Err(ProgramError::InvalidInstructionData);
    };
    if *t == 0 || *t > b.key_count {
        return Err(BunkerError::BadThreshold.into());
    }
    b.threshold = *t;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stake_ids_match_sdk() {
        assert_eq!(STAKE_PROGRAM_ID.as_array(), &solana_sdk_ids::stake::ID.to_bytes());
        assert_eq!(STAKE_HISTORY_ID.as_array(), &solana_sdk_ids::sysvar::stake_history::ID.to_bytes());
        assert_eq!(CLOCK_ID.as_array(), &solana_sdk_ids::sysvar::clock::ID.to_bytes());
    }
}
