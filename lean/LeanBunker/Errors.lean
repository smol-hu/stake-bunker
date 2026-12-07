/-
  LeanBunker.Errors — the bunker's custom errors (SPEC §8) and their `ProgramError` encoding.

  The entrypoint returns Rust's `ProgramError` u64 encoding: `Custom(n)` for `n ≠ 0` is `n`,
  and `Custom(0)` is `0x1_0000_0000` (a raw 0 would mean success).
-/
import LeanSVM

open LeanSVM

namespace LeanBunker

/-- SPEC §8 custom errors, in code order (`Custom(0)` .. `Custom(14)`). Append-only. -/
inductive BunkerError where
  | alreadyFinalized
  | notFinalized
  | badThreshold
  | keySlotFilled
  | keyIndexOutOfRange
  | missingKeys
  | noPending
  | alreadyApproved
  | badSignature
  | insufficientApprovals
  | hashMismatch
  | accountMismatch
  | badPubkey
  | duplicateKey
  | withdrawerIsBunker

/-- The entrypoint return value of `Custom(code)`. -/
@[inline] def BunkerError.code : BunkerError → UInt64
  | .alreadyFinalized      => 0x1_0000_0000
  | .notFinalized          => 1
  | .badThreshold          => 2
  | .keySlotFilled         => 3
  | .keyIndexOutOfRange    => 4
  | .missingKeys           => 5
  | .noPending             => 6
  | .alreadyApproved       => 7
  | .badSignature          => 8
  | .insufficientApprovals => 9
  | .hashMismatch          => 10
  | .accountMismatch       => 11
  | .badPubkey             => 12
  | .duplicateKey          => 13
  | .withdrawerIsBunker    => 14

/-- No bunker error is encoded as success. -/
theorem BunkerError.code_ne_zero (e : BunkerError) : e.code ≠ 0 := by
  cases e <;> decide

/-- Fail with bunker error `e`. -/
@[inline] def fail (e : BunkerError) : SolanaM α := SolanaM.fail e.code

/-- `ProgramError::IncorrectAuthority` (built-in 26; not among `LeanSVM.Err`). -/
abbrev ERR_INCORRECT_AUTHORITY : UInt64 := 0x0000001a00000000

end LeanBunker
