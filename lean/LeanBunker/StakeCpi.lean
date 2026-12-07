/-
  LeanBunker.StakeCpi — the native stake program CPIs of the stake actions (SPEC §6.3 "What each
  action does") and their account checks (SPEC §6.3 "Accounts per action").

  Bincode instruction data exactly as `core/src/stake_ix.rs`:
    Withdraw  `u32 4 ‖ lamports:u64`                                   12 bytes
    Authorize `u32 1 ‖ new_authority[32] ‖ u32 1 (Withdrawer)`         40 bytes
    SetLockup `u32 6 ‖ Option<i64> ‖ Option<u64> ‖ Option<[32]>`       6 to 55 bytes
  Account metas as Rust `execute.rs`: the bunker is passed read-only and signs as the stake
  account's lockup custodian through the 4-seed PDA signer (`writeBunkerSigner`).

  C ABI buffers as `LeanSVM.CPI`: `SolInstruction` 40 B, `SolAccountMeta` 16 B,
  `SolAccountInfo` 56 B. The program id is the pinned `STAKE_PROGRAM_ID`, written to the stack.
-/
import LeanSVM
import LeanBunker.Consts
import LeanBunker.Errors

open LeanSVM
open LeanSVM.CPI

namespace LeanBunker.StakeCpi

open LeanBunker

/-- `StakeInstruction` variant indices and `StakeAuthorize::Withdrawer` (bincode u32). -/
abbrev IX_AUTHORIZE : UInt32 := 1
abbrev IX_WITHDRAW : UInt32 := 4
abbrev IX_SET_LOCKUP : UInt32 := 6
abbrev STAKE_AUTHORIZE_WITHDRAWER : UInt32 := 1

/-! ### Account checks (Rust `check_named_writable`, `check_sysvar`, `check_stake_program`,
    `check_signer`) -/

/-- `acc` must be the account the action names (the 32 bytes at `named`, `AccountMismatch`) and
    writable (`InvalidArgument`). -/
@[noinline] def checkNamedWritable (acc : AccountView) (named : Ptr) : SolanaM Unit := do
  let same ← pubkeyEq (AccountView.keyPtr acc) named
  unless same do fail .accountMismatch
  let w ← AccountView.isWritable acc
  SolanaM.require w Err.invalidArgument

/-- `acc` must be the clock sysvar (`InvalidArgument`). -/
@[inline] def checkClock (acc : AccountView) : SolanaM Unit := do
  let ok ← keyIs (AccountView.keyPtr acc) CLOCK_SYSVAR_ID
  SolanaM.require ok Err.invalidArgument

/-- `acc` must be the stake history sysvar (`InvalidArgument`). -/
@[inline] def checkStakeHistory (acc : AccountView) : SolanaM Unit := do
  let ok ← keyIs (AccountView.keyPtr acc) STAKE_HISTORY_SYSVAR_ID
  SolanaM.require ok Err.invalidArgument

/-- `acc` must be the stake program (`IncorrectProgramId`). -/
@[inline] def checkStakeProgram (acc : AccountView) : SolanaM Unit := do
  let ok ← keyIs (AccountView.keyPtr acc) STAKE_PROGRAM_ID
  SolanaM.require ok Err.incorrectProgramId

/-- `acc` (the withdrawer) must sign this instruction (`MissingRequiredSignature`); its signature
    is only passed through, the stake program checks it is the stake's real withdrawer. -/
@[inline] def checkSigner (acc : AccountView) : SolanaM Unit := do
  let s ← AccountView.isSigner acc
  SolanaM.require s Err.missingRequiredSignature

/-! ### CPIs -/

/-- The 32-byte `STAKE_PROGRAM_ID` at `p`. -/
@[inline] def writeStakeProgramId (p : Ptr) : SolanaM Unit := do
  storeU64 p 0  STAKE_PROGRAM_ID.1
  storeU64 p 8  STAKE_PROGRAM_ID.2.1
  storeU64 p 16 STAKE_PROGRAM_ID.2.2.1
  storeU64 p 24 STAKE_PROGRAM_ID.2.2.2

/-- Stake `Withdraw(lamports)`, metas `[stake w, recipient w, clock, stake_history,
    withdrawer s, bunker s]`; the bunker signs through `signer` (a `SolSignerSeedsC*`). -/
@[noinline] def withdraw (stake recipient clock history withdrawer bunker : AccountView)
    (lamports : UInt64) (signer : Ptr) : SolanaM Unit := do
  -- 40 ix + 96 metas + 336 infos + 16 data (12 used) + 32 program id = 520 bytes
  let buf ← stackAlloc 520
  let metas := buf + 40
  let infos := buf + 136
  let data  := buf + 472
  let pid   := buf + 488
  writeStakeProgramId pid
  storeU32 data 0 IX_WITHDRAW
  storeU64 data 4 lamports
  writeMeta metas        stake      1 0
  writeMeta (metas + 16) recipient  1 0
  writeMeta (metas + 32) clock      0 0
  writeMeta (metas + 48) history    0 0
  writeMeta (metas + 64) withdrawer 0 1
  writeMeta (metas + 80) bunker     0 1
  writeAccountInfo infos         stake
  writeAccountInfo (infos + 56)  recipient
  writeAccountInfo (infos + 112) clock
  writeAccountInfo (infos + 168) history
  writeAccountInfo (infos + 224) withdrawer
  writeAccountInfo (infos + 280) bunker
  writeInstruction buf pid metas 6 data 12
  let rc ← sysInvokeSignedC buf infos 6 signer 1
  SolanaM.require (rc == 0) rc

/-- Stake `Authorize(newKey, Withdrawer)` (`newKey` = 32 bytes), metas `[stake w, clock,
    withdrawer s, bunker s]`; the bunker signs through `signer`. -/
@[noinline] def authorizeWithdrawer (stake clock withdrawer bunker : AccountView) (newKey : Ptr)
    (signer : Ptr) : SolanaM Unit := do
  -- 40 ix + 64 metas + 224 infos + 40 data + 32 program id = 400 bytes
  let buf ← stackAlloc 400
  let metas := buf + 40
  let infos := buf + 104
  let data  := buf + 328
  let pid   := buf + 368
  writeStakeProgramId pid
  storeU32 data 0 IX_AUTHORIZE
  pubkeyCopy (data + 4) newKey
  storeU32 data 36 STAKE_AUTHORIZE_WITHDRAWER
  writeMeta metas        stake      1 0
  writeMeta (metas + 16) clock      0 0
  writeMeta (metas + 32) withdrawer 0 1
  writeMeta (metas + 48) bunker     0 1
  writeAccountInfo infos         stake
  writeAccountInfo (infos + 56)  clock
  writeAccountInfo (infos + 112) withdrawer
  writeAccountInfo (infos + 168) bunker
  writeInstruction buf pid metas 4 data 40
  let rc ← sysInvokeSignedC buf infos 4 signer 1
  SolanaM.require (rc == 0) rc

/-- Bincode `Option<u64>` at `data + off`: `0`, or `1 ‖ v`. Returns the offset after it. -/
@[inline] def putOptU64 (data off : UInt64) (has : Bool) (v : UInt64) : SolanaM UInt64 := do
  if has then
    storeU8 data off 1
    storeU64 data (off + 1) v
    return off + 9
  else
    storeU8 data off 0
    return off + 1

/-- Stake `SetLockup(LockupArgs { unix_timestamp, epoch, custodian })`, each field present iff
    its flag (`unixTs` holds the i64 bits, `custodian` points to 32 bytes), metas
    `[stake w, bunker s]`; the bunker signs (as the current custodian) through `signer`. -/
@[noinline] def setLockup (stake bunker : AccountView) (hasUnixTs : Bool) (unixTs : UInt64)
    (hasEpoch : Bool) (epoch : UInt64) (hasCustodian : Bool) (custodian : Ptr) (signer : Ptr) :
    SolanaM Unit := do
  -- 40 ix + 32 metas + 112 infos + 56 data (≤ 55 used) + 32 program id = 272 bytes
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  let pid   := buf + 240
  writeStakeProgramId pid
  storeU32 data 0 IX_SET_LOCKUP
  let o1 ← putOptU64 data 4 hasUnixTs unixTs
  let o2 ← putOptU64 data o1 hasEpoch epoch
  let len ← if hasCustodian then do
      storeU8 data o2 1
      pubkeyCopy (data + o2 + 1) custodian
      pure (o2 + 33)
    else do
      storeU8 data o2 0
      pure (o2 + 1)
  writeMeta metas        stake  1 0
  writeMeta (metas + 16) bunker 0 1
  writeAccountInfo infos        stake
  writeAccountInfo (infos + 56) bunker
  writeInstruction buf pid metas 2 data len
  let rc ← sysInvokeSignedC buf infos 2 signer 1
  SolanaM.require (rc == 0) rc

end LeanBunker.StakeCpi
