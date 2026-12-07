//! Instruction builders shared by the CLI and the tests.

use solana_instruction::{AccountMeta, Instruction};
use solana_pubkey::Pubkey;
use stake_bunker_core::{Action, MAX_ENCODED_LEN};

pub const TAG_INIT: u8 = 0;
pub const TAG_ADD_KEY: u8 = 1;
pub const TAG_FINALIZE: u8 = 2;
pub const TAG_PROPOSE: u8 = 3;
pub const TAG_APPROVE: u8 = 4;
pub const TAG_EXECUTE: u8 = 5;
pub const TAG_EXECUTE_WITH_SIGS: u8 = 6;

/// The stateless `falcon-verify` program the Lean bunker calls over CPI (return data = verdict).
pub const LEAN_VERIFIER_ID: Pubkey = Pubkey::from_str_const("7kU2N9ZLbjvFLBUnMD3PLQqsD65TAH8JUyzkz7utDymX");

/// The Bunker PDA (also the stake custodian): seeds `[b"bunker", initializer, bunker_id]`.
/// Binding the initializer stops anyone else from squatting or front-running an id.
pub fn bunker_pda(program_id: &Pubkey, initializer: &Pubkey, bunker_id: &[u8; 32]) -> (Pubkey, u8) {
    Pubkey::find_program_address(&[b"bunker", initializer.as_ref(), bunker_id], program_id)
}

/// InitBunker: creates the bunker PDA. `payer` and `initializer` must both sign.
pub fn ix_init(
    program_id: &Pubkey,
    payer: &Pubkey,
    initializer: &Pubkey,
    bunker_id: &[u8; 32],
    threshold: u8,
    key_count: u8,
) -> Instruction {
    let mut data = Vec::with_capacity(35);
    data.push(TAG_INIT);
    data.extend_from_slice(bunker_id);
    data.push(threshold);
    data.push(key_count);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*payer, true),
            AccountMeta::new_readonly(*initializer, true),
            AccountMeta::new(bunker_pda(program_id, initializer, bunker_id).0, false),
            AccountMeta::new_readonly(solana_sdk_ids::system_program::ID, false),
        ],
        data,
    }
}

/// AddKey: stores the raw 897-byte Falcon-512 public key in slot `index`.
pub fn ix_add_key(
    program_id: &Pubkey,
    initializer: &Pubkey,
    bunker_id: &[u8; 32],
    index: u8,
    raw_pk: &[u8; 897],
) -> Instruction {
    let mut data = Vec::with_capacity(2 + 897);
    data.push(TAG_ADD_KEY);
    data.push(index);
    data.extend_from_slice(raw_pk);
    Instruction {
        program_id: *program_id,
        accounts: setup_accounts(program_id, initializer, bunker_id),
        data,
    }
}

/// Finalize: ends the setup phase.
pub fn ix_finalize(program_id: &Pubkey, initializer: &Pubkey, bunker_id: &[u8; 32]) -> Instruction {
    Instruction {
        program_id: *program_id,
        accounts: setup_accounts(program_id, initializer, bunker_id),
        data: vec![TAG_FINALIZE],
    }
}

fn setup_accounts(program_id: &Pubkey, initializer: &Pubkey, bunker_id: &[u8; 32]) -> Vec<AccountMeta> {
    vec![
        AccountMeta::new_readonly(*initializer, true),
        AccountMeta::new(bunker_pda(program_id, initializer, bunker_id).0, false),
    ]
}

/// Propose: pending = `action_hash`, approvals = only `key_index`. Needs a valid
/// Falcon signature from that key over `approval_message(.., nonce, action_hash)`.
/// No signer is required (the signature is the authority); the fee payer is separate.
pub fn ix_propose(
    program_id: &Pubkey,
    bunker: &Pubkey,
    action_hash: &[u8; 32],
    key_index: u8,
    sig: &[u8; 666],
) -> Instruction {
    let mut data = Vec::with_capacity(1 + 32 + 1 + 666);
    data.push(TAG_PROPOSE);
    data.extend_from_slice(action_hash);
    data.push(key_index);
    data.extend_from_slice(sig);
    Instruction { program_id: *program_id, accounts: vec![AccountMeta::new(*bunker, false)], data }
}

/// Approve: adds `key_index` to the pending proposal's approvals.
pub fn ix_approve(program_id: &Pubkey, bunker: &Pubkey, key_index: u8, sig: &[u8; 666]) -> Instruction {
    let mut data = Vec::with_capacity(1 + 1 + 666);
    data.push(TAG_APPROVE);
    data.push(key_index);
    data.extend_from_slice(sig);
    Instruction { program_id: *program_id, accounts: vec![AccountMeta::new(*bunker, false)], data }
}

/// Execute: data is the raw encoded `action`; `extra_accounts` follow the bunker (the
/// per-action account list from the wire-format table; none for key operations).
pub fn ix_execute(
    program_id: &Pubkey,
    bunker: &Pubkey,
    action: &Action,
    extra_accounts: &[AccountMeta],
) -> Instruction {
    let mut buf = [0u8; MAX_ENCODED_LEN];
    let n = action.encode(&mut buf);
    let mut data = Vec::with_capacity(1 + n);
    data.push(TAG_EXECUTE);
    data.extend_from_slice(&buf[..n]);
    let mut accounts = vec![AccountMeta::new(*bunker, false)];
    accounts.extend_from_slice(extra_accounts);
    Instruction { program_id: *program_id, accounts, data }
}

/// ExecuteWithSigs: the action and `threshold`-many Falcon signatures in ONE instruction,
/// no Propose/Approve. Each `(key_index, sig)` must sign
/// `approval_message(.., current nonce, sha256(action))`. Two signatures already exceed
/// the legacy 1232-byte limit, so send it in a v1 transaction (up to 4096 bytes).
/// Accounts are the same as for `ix_execute`.
pub fn ix_execute_with_sigs(
    program_id: &Pubkey,
    bunker: &Pubkey,
    action: &Action,
    sigs: &[(u8, [u8; 666])],
    extra_accounts: &[AccountMeta],
) -> Instruction {
    let mut buf = [0u8; MAX_ENCODED_LEN];
    let n = action.encode(&mut buf);
    let mut data = Vec::with_capacity(2 + sigs.len() * 667 + n);
    data.push(TAG_EXECUTE_WITH_SIGS);
    data.push(sigs.len() as u8);
    for (index, sig) in sigs {
        data.push(*index);
        data.extend_from_slice(sig);
    }
    data.extend_from_slice(&buf[..n]);
    let mut accounts = vec![AccountMeta::new(*bunker, false)];
    accounts.extend_from_slice(extra_accounts);
    Instruction { program_id: *program_id, accounts, data }
}

/// Lean bunker account list: the `falcon-verify` program account sits right after the
/// bunker for the instructions that verify signatures (AddKey: index 2; Propose, Approve,
/// Execute, ExecuteWithSigs: index 1). Other instructions (and empty data) are unchanged,
/// and so is an instruction with too few accounts to reach that index (it goes to the
/// program as is, which rejects it with `NotEnoughAccountKeys`).
pub fn with_verifier(mut ix: Instruction, verifier: &Pubkey) -> Instruction {
    let at = match ix.data.first() {
        Some(&TAG_ADD_KEY) => 2,
        Some(&(TAG_PROPOSE | TAG_APPROVE | TAG_EXECUTE | TAG_EXECUTE_WITH_SIGS)) => 1,
        _ => return ix,
    };
    if ix.accounts.len() < at {
        return ix;
    }
    ix.accounts.insert(at, AccountMeta::new_readonly(*verifier, false));
    ix
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn with_verifier_inserts_after_the_bunker() {
        let p = Pubkey::new_unique();
        let v = Pubkey::new_unique();
        let init = Pubkey::new_unique();
        let id = [9u8; 32];
        let bunker = bunker_pda(&p, &init, &id).0;
        let sig = [0u8; 666];
        let act = Action::SetThreshold { threshold: 2 };
        let extra = [AccountMeta::new(Pubkey::new_unique(), false)];
        let verifier = AccountMeta::new_readonly(v, false);

        let add = ix_add_key(&p, &init, &id, 0, &[0u8; 897]);
        let got = with_verifier(add.clone(), &v);
        assert_eq!(got.accounts.len(), add.accounts.len() + 1);
        assert_eq!(got.accounts[..2], add.accounts[..2]);
        assert_eq!(got.accounts[2], verifier);
        assert_eq!((got.program_id, &got.data), (add.program_id, &add.data));

        for ix in [
            ix_propose(&p, &bunker, &[1u8; 32], 0, &sig),
            ix_approve(&p, &bunker, 1, &sig),
            ix_execute(&p, &bunker, &act, &extra),
            ix_execute_with_sigs(&p, &bunker, &act, &[(0, sig), (1, sig)], &extra),
        ] {
            let got = with_verifier(ix.clone(), &v);
            assert_eq!(got.accounts.len(), ix.accounts.len() + 1);
            assert_eq!(got.accounts[0], ix.accounts[0]);
            assert_eq!(got.accounts[1], verifier);
            assert_eq!(got.accounts[2..], ix.accounts[1..]);
            assert_eq!((got.program_id, &got.data), (ix.program_id, &ix.data));
        }

        for ix in [
            ix_init(&p, &init, &init, &id, 2, 3),
            ix_finalize(&p, &init, &id),
            Instruction { program_id: p, accounts: vec![AccountMeta::new(bunker, false)], data: vec![] },
        ] {
            assert_eq!(with_verifier(ix.clone(), &v), ix);
        }

        // too few accounts to insert at the verifier's index: unchanged, no panic
        let mut short_add = add.clone();
        short_add.accounts.truncate(1);
        let mut no_accounts = ix_approve(&p, &bunker, 1, &sig);
        no_accounts.accounts.clear();
        for ix in [short_add, no_accounts] {
            assert_eq!(with_verifier(ix.clone(), &v), ix);
        }
    }
}
