//! Turning a failed transaction into a message about the program that actually failed.
//!
//! Custom error codes overlap between programs (`Custom(1)` is `NotFinalized` in the bunker
//! program and `LockupInForce` in the stake program), so a code is only named once we know
//! WHICH program raised it. The logs say: the innermost failing program logs
//! `Program <id> failed: custom program error: 0x..` first; the outer instruction's program
//! (ours, when the stake program failed inside our CPI) fails afterwards with the same code.

use solana_instruction::error::InstructionError;
use solana_pubkey::Pubkey;
use solana_transaction_error::TransactionError;

/// (code, name, what it means). Codes are append-only in the program (`program/src/error.rs`).
pub const BUNKER_ERRORS: &[(u32, &str, &str)] = &[
    (0, "AlreadyFinalized", "setup is over; the keys can no longer be changed this way"),
    (1, "NotFinalized", "the bunker is not finalized yet"),
    (2, "BadThreshold", "threshold must be between 1 and the number of keys"),
    (3, "KeySlotFilled", "that key slot already holds a key"),
    (4, "KeyIndexOutOfRange", "key index is out of range"),
    (5, "MissingKeys", "not all key slots are filled"),
    (6, "NoPending", "there is no pending proposal"),
    (7, "AlreadyApproved", "that key already approved this proposal"),
    (8, "BadSignature", "the Falcon signature does not verify (wrong key, nonce or action)"),
    (9, "InsufficientApprovals", "not enough approvals to reach the threshold"),
    (10, "HashMismatch", "the action does not match the pending proposal's hash"),
    (11, "AccountMismatch", "the accounts passed do not match the action"),
    (12, "BadPubkey", "not a valid Falcon-512 public key"),
    (13, "DuplicateKey", "the same Falcon key was given for two slots"),
    (14, "WithdrawerIsBunker", "the new withdrawer cannot be the bunker itself"),
];

/// Native stake program errors (`solana_stake_interface::error::StakeError`; order pinned in tests).
pub const STAKE_ERRORS: &[(u32, &str)] = &[
    (0, "NoCreditsToRedeem"),
    (1, "LockupInForce"),
    (2, "AlreadyDeactivated"),
    (3, "TooSoonToRedelegate"),
    (4, "InsufficientStake"),
    (5, "MergeTransientStake"),
    (6, "MergeMismatch"),
    (7, "CustodianMissing"),
    (8, "CustodianSignatureMissing"),
    (9, "InsufficientReferenceVotes"),
    (10, "VoteAddressMismatch"),
    (11, "MinimumDelinquentEpochsForDeactivationNotMet"),
    (12, "InsufficientDelegation"),
    (13, "RedelegateTransientOrInactiveStake"),
    (14, "RedelegateToSameVoteAccount"),
    (15, "RedelegatedStakeMustFullyActivateBeforeDeactivationIsPermitted"),
    (16, "EpochRewardsActive"),
];

pub fn bunker_error_name(code: u32) -> Option<&'static str> {
    BUNKER_ERRORS.iter().find(|e| e.0 == code).map(|e| e.1)
}

pub fn stake_error_name(code: u32) -> Option<&'static str> {
    STAKE_ERRORS.iter().find(|e| e.0 == code).map(|e| e.1)
}

/// The program that raised the error: the first `Program <id> failed` line in the logs (the
/// innermost failure), else the program of the failing top-level instruction.
pub fn failing_program(logs: &[String], ix_programs: &[Pubkey], ix_index: usize) -> Option<Pubkey> {
    logs.iter()
        .find_map(|l| {
            let rest = l.strip_prefix("Program ")?;
            let (id, tail) = rest.split_once(' ')?;
            tail.starts_with("failed").then(|| id.parse::<Pubkey>().ok()).flatten()
        })
        .or_else(|| ix_programs.get(ix_index).copied())
}

/// One-line explanation of a failed transaction.
pub fn explain(err: &TransactionError, logs: &[String], ix_programs: &[Pubkey], bunker_program: &Pubkey) -> String {
    let TransactionError::InstructionError(idx, ie) = err else {
        return format!("transaction failed: {err}");
    };
    let program = failing_program(logs, ix_programs, *idx as usize);
    let who = match program {
        Some(p) if p == *bunker_program => "bunker program".to_string(),
        Some(p) if p == solana_sdk_ids::stake::ID => "stake program".to_string(),
        Some(p) => format!("program {p}"),
        None => "unknown program".to_string(),
    };
    if let InstructionError::Custom(code) = ie {
        let named = match program {
            Some(p) if p == *bunker_program => BUNKER_ERRORS
                .iter()
                .find(|e| e.0 == *code)
                .map(|e| format!("{} ({})", e.1, e.2)),
            Some(p) if p == solana_sdk_ids::stake::ID => stake_error_name(*code).map(|n| n.to_string()),
            _ => None,
        };
        return match named {
            Some(n) => format!("{who} failed: {n} [Custom({code})]"),
            None => format!("{who} failed with Custom({code})"),
        };
    }
    format!("{who} failed: {ie}")
}

/// Logs of a landed transaction (best effort), so a stake failure inside our CPI is named
/// correctly. Accepts v1 transactions (the one-shot): `max_supported_transaction_version: 1`;
/// with 0 the RPC refuses to return a v1 transaction at all. Base64 encoding, because only the
/// meta (logs) is needed and the message format then does not matter.
pub fn fetch_logs(rpc: &solana_rpc_client::rpc_client::RpcClient, sig: &solana_signature::Signature) -> Option<Vec<String>> {
    use solana_commitment_config::CommitmentConfig;
    use solana_rpc_client_api::config::RpcTransactionConfig;
    use solana_transaction_status_client_types::{option_serializer::OptionSerializer, UiTransactionEncoding};
    let cfg = RpcTransactionConfig {
        encoding: Some(UiTransactionEncoding::Base64),
        commitment: Some(CommitmentConfig::confirmed()),
        max_supported_transaction_version: Some(1),
    };
    let tx = rpc.get_transaction_with_config(sig, cfg).ok()?;
    match tx.transaction.meta?.log_messages {
        OptionSerializer::Some(l) => Some(l),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use solana_stake_interface::error::StakeError;
    use stake_bunker_program::BunkerError;

    const BUNKER: Pubkey = Pubkey::new_from_array([7; 32]);

    #[test]
    fn bunker_table_is_pinned_to_the_program_enum() {
        use BunkerError::*;
        let all = [
            AlreadyFinalized, NotFinalized, BadThreshold, KeySlotFilled, KeyIndexOutOfRange, MissingKeys,
            NoPending, AlreadyApproved, BadSignature, InsufficientApprovals, HashMismatch, AccountMismatch,
            BadPubkey, DuplicateKey, WithdrawerIsBunker,
        ];
        assert_eq!(all.len(), BUNKER_ERRORS.len());
        for e in all {
            let name = format!("{e:?}");
            assert_eq!(bunker_error_name(e as u32), Some(name.as_str()), "{name}");
        }
        assert_eq!(bunker_error_name(15), None);
    }

    #[test]
    fn stake_table_is_pinned_to_the_interface_enum() {
        use StakeError::*;
        let all = [
            NoCreditsToRedeem, LockupInForce, AlreadyDeactivated, TooSoonToRedelegate, InsufficientStake,
            MergeTransientStake, MergeMismatch, CustodianMissing, CustodianSignatureMissing,
            InsufficientReferenceVotes, VoteAddressMismatch, MinimumDelinquentEpochsForDeactivationNotMet,
            InsufficientDelegation, RedelegateTransientOrInactiveStake, RedelegateToSameVoteAccount,
            RedelegatedStakeMustFullyActivateBeforeDeactivationIsPermitted, EpochRewardsActive,
        ];
        assert_eq!(all.len(), STAKE_ERRORS.len());
        for e in all {
            let name = format!("{e:?}");
            assert_eq!(stake_error_name(e as u32), Some(name.as_str()), "{name}");
        }
    }

    fn custom(code: u32) -> TransactionError {
        TransactionError::InstructionError(1, InstructionError::Custom(code))
    }

    #[test]
    fn custom_1_is_named_by_the_program_that_failed() {
        let stake = solana_sdk_ids::stake::ID;
        let budget = Pubkey::new_unique();
        let programs = [budget, BUNKER];
        // our own NotFinalized
        let ours = vec![
            format!("Program {BUNKER} invoke [1]"),
            format!("Program {BUNKER} failed: custom program error: 0x1"),
        ];
        let m = explain(&custom(1), &ours, &programs, &BUNKER);
        assert!(m.starts_with("bunker program failed: NotFinalized"), "{m}");
        // the stake program failing inside our CPI: stake logs first, then ours
        let cpi = vec![
            format!("Program {BUNKER} invoke [1]"),
            format!("Program {stake} invoke [2]"),
            format!("Program {stake} failed: custom program error: 0x1"),
            format!("Program {BUNKER} failed: custom program error: 0x1"),
        ];
        let m = explain(&custom(1), &cpi, &programs, &BUNKER);
        assert!(m.starts_with("stake program failed: LockupInForce"), "{m}");
        assert!(!m.contains("NotFinalized"));
        // no logs: fall back to the failing instruction's own program
        let m = explain(&custom(9), &[], &programs, &BUNKER);
        assert!(m.contains("InsufficientApprovals"), "{m}");
        // a third program is never named with our tables
        let other = Pubkey::new_unique();
        let logs = vec![format!("Program {other} failed: custom program error: 0x1")];
        let m = explain(&custom(1), &logs, &programs, &BUNKER);
        assert!(m.contains(&other.to_string()) && !m.contains("NotFinalized") && !m.contains("LockupInForce"), "{m}");
        // non-custom errors and non-instruction errors
        let m = explain(&TransactionError::InstructionError(1, InstructionError::MissingRequiredSignature), &ours[..1], &programs, &BUNKER);
        assert!(m.starts_with("bunker program failed") || m.starts_with("unknown"), "{m}");
        assert!(explain(&TransactionError::BlockhashNotFound, &[], &programs, &BUNKER).contains("transaction failed"));
    }
}
