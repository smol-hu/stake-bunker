/-
  LeanBunker.Consts — pinned program and sysvar ids, as 4 little-endian `UInt64` words.
-/
import LeanSVM

open LeanSVM
open LeanSVM.CPI (PubkeyWords)

namespace LeanBunker

/-- `falcon-verify` (`7kU2N9ZLbjvFLBUnMD3PLQqsD65TAH8JUyzkz7utDymX`): the only program whose
    Prepare/Verify answers the bunker accepts. -/
abbrev VERIFIER_ID : PubkeyWords :=
  (0x90bd3f1be6a64864, 0x047c8b56ebf792bb, 0x4575baa2629f7f99, 0x861b882855f6a3ba)

/-- Native stake program (`Stake11111111111111111111111111111111111111`). -/
abbrev STAKE_PROGRAM_ID : PubkeyWords :=
  (0x2a54379117d8a106, 0xb27a2afebd373498, 0x2b72788a5c537f55, 0x00000000c09da468)

/-- System program (`11111111111111111111111111111111`, all zero). -/
abbrev SYSTEM_PROGRAM_ID : PubkeyWords := (0, 0, 0, 0)

/-- Clock sysvar (`SysvarC1ock11111111111111111111111111111111`). -/
abbrev CLOCK_SYSVAR_ID : PubkeyWords :=
  (0xc974c71817d5a706, 0xb65e1d6998635628, 0x5c6d4b9ba3b85e8b, 0x00000000215b5573)

/-- Stake history sysvar (`SysvarStakeHistory1111111111111111111111111`). -/
abbrev STAKE_HISTORY_SYSVAR_ID : PubkeyWords :=
  (0xd084351917d5a706, 0x20131d43b39bedfe, 0x56b8571b2844e56b, 0x000000f45f37c56c)

/-- Whether the 32 bytes at `p` are the key `w`. -/
@[inline] def keyIs (p : Ptr) (w : PubkeyWords) : SolanaM Bool := do
  let a ← loadU64 p 0
  let b ← loadU64 p 8
  let c ← loadU64 p 16
  let d ← loadU64 p 24
  return a == w.1 && b == w.2.1 && c == w.2.2.1 && d == w.2.2.2

end LeanBunker
