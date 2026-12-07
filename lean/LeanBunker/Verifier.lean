/-
  LeanBunker.Verifier — the pinned `falcon-verify` program and the two CPIs to it.

  falcon-verify interface (no accounts, verdict in return data):
    tag 0 Prepare `[0] ‖ raw_pk[897]`  → return data = prepared key (1024 B), none for a bad key;
    tag 1 Verify  `[1] ‖ prepared[1024] ‖ sig[666] ‖ msg` → return data `[1]` valid / `[0]` invalid.
  Agave clears return data at the start of every instruction (CPI included), so a value read
  right after the CPI was set by that CPI (or is empty).
-/
import LeanSVM
import LeanBunker.Consts

open LeanSVM
open LeanSVM.CPI

namespace LeanBunker

/-- Fail `IncorrectProgramId` unless `acc` is the pinned `falcon-verify` program. -/
@[noinline] def checkVerifier (acc : AccountView) : SolanaM Unit := do
  let ok ← keyIs (AccountView.keyPtr acc) VERIFIER_ID
  SolanaM.require ok Err.incorrectProgramId

/-- CPI Prepare on the 897-byte raw key at `rawPk`; the 1024-byte prepared key goes straight to
    `out`. Returns `false` iff the verifier returned no data (an undecodable key). Any other
    length, or return data from a program other than `VERIFIER_ID`, fails `InvalidAccountData`
    (bytes already copied to `out` are reverted with the failed transaction). -/
@[noinline] def cpiPrepare (verifier : AccountView) (rawPk out : Ptr) : SolanaM Bool := do
  -- 40 ix + 904 data (898 used) + 32 return-data program id = 976 bytes
  let buf ← stackAlloc 976
  let data := buf + 40
  let pid := buf + 944
  storeU8 data 0 0
  memcpy (data + 1) rawPk 897
  writeInstruction buf (AccountView.keyPtr verifier) buf 0 data 898
  let rc ← sysInvokeSignedC buf 0 0 0 0
  SolanaM.require (rc == 0) rc
  let n ← getReturnData out 1024 pid
  if n == 0 then
    return false
  let fromVerifier ← keyIs pid VERIFIER_ID
  SolanaM.require (n == 1024 && fromVerifier) Err.invalidAccountData
  return true

/-- Largest `msg` `cpiVerify` takes (the 119-byte approval message, SPEC §4). -/
abbrev MAX_VERIFY_MSG : UInt64 := 119

/-- CPI Verify of the 666-byte signature at `sig` over `msg[0..msgLen)` (`msgLen ≤ 119`) by the
    1024-byte prepared key at `pk`. `true` iff the return data is `[1]` from `VERIFIER_ID`,
    `false` iff it is `[0]` from `VERIFIER_ID`; anything else fails `InvalidAccountData`. -/
@[noinline] def cpiVerify (verifier : AccountView) (pk sig msg : Ptr) (msgLen : UInt64) :
    SolanaM Bool := do
  -- 40 ix + 1816 data (≤ 1810 used) + 32 return-data program id + 8 verdict = 1896 bytes
  let buf ← stackAlloc 1896
  SolanaM.require (msgLen <= MAX_VERIFY_MSG) Err.invalidArgument
  let data := buf + 40
  let pid := buf + 1856
  let verdict := buf + 1888
  storeU8 data 0 1
  memcpy (data + 1) pk 1024
  memcpy (data + 1025) sig 666
  memcpy (data + 1691) msg msgLen
  writeInstruction buf (AccountView.keyPtr verifier) buf 0 data (1691 + msgLen)
  let rc ← sysInvokeSignedC buf 0 0 0 0
  SolanaM.require (rc == 0) rc
  let n ← getReturnData verdict 1 pid
  SolanaM.require (n == 1) Err.invalidAccountData
  let fromVerifier ← keyIs pid VERIFIER_ID
  SolanaM.require fromVerifier Err.invalidAccountData
  let v ← loadU8 verdict 0
  if v == 1 then
    return true
  SolanaM.require (v == 0) Err.invalidAccountData
  return false

end LeanBunker
