use pinocchio::error::ProgramError;

/// Custom program errors. The numeric value is the `Custom(code)` the runtime reports;
/// codes are append-only (never renumber).
#[repr(u32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BunkerError {
    AlreadyFinalized = 0,
    NotFinalized = 1,
    BadThreshold = 2,
    KeySlotFilled = 3,
    KeyIndexOutOfRange = 4,
    MissingKeys = 5,
    NoPending = 6,
    AlreadyApproved = 7,
    BadSignature = 8,
    InsufficientApprovals = 9,
    HashMismatch = 10,
    AccountMismatch = 11,
    BadPubkey = 12,
    /// The same Falcon key was supplied for two slots (would let one holder count twice).
    DuplicateKey = 13,
    /// AuthorizeWithdrawer to the bunker's own address (the quorum alone would then control
    /// the stake: the two-factor property would be lost).
    WithdrawerIsBunker = 14,
}

impl From<BunkerError> for ProgramError {
    fn from(e: BunkerError) -> Self {
        ProgramError::Custom(e as u32)
    }
}

#[cfg(test)]
mod tests {
    use super::BunkerError::*;

    /// SPEC: error codes are frozen and append-only. Renumbering any of these breaks clients.
    #[test]
    fn error_codes_are_frozen() {
        let codes = [
            (AlreadyFinalized, 0),
            (NotFinalized, 1),
            (BadThreshold, 2),
            (KeySlotFilled, 3),
            (KeyIndexOutOfRange, 4),
            (MissingKeys, 5),
            (NoPending, 6),
            (AlreadyApproved, 7),
            (BadSignature, 8),
            (InsufficientApprovals, 9),
            (HashMismatch, 10),
            (AccountMismatch, 11),
            (BadPubkey, 12),
            (DuplicateKey, 13),
            (WithdrawerIsBunker, 14),
        ];
        for (e, n) in codes {
            assert_eq!(e as u32, n, "{e:?}");
        }
    }
}
