/-
  LeanBunker.Handlers.Execute — Execute (tag 5) and ExecuteWithSigs (tag 6).

  Same checks, in the same order and with the same errors, as SPEC §6.3 and the Rust
  `program/src/processor/execute.rs`. The one difference: both take the pinned `falcon-verify`
  program as the second account (`bunker, verifier, <action accounts>`), checked right after the
  account count, and the action's accounts are counted after those two. Signatures (tag 6) are
  verified and ReplaceKey keys prepared over CPI to it.

  Shared tail (`runAction`, Rust `apply_local` + state writes + `run_stake_action`): the action
  tag must be known, the action's accounts exact (fewer `NotEnoughAccountKeys`, more
  `InvalidAccountData`), the bytes strictly decoded; then the key actions change the bunker, the
  nonce is consumed (`nonce := nonce + 1`) and the proposal cleared (`pending := 0`,
  `approvals := 0`), and only then do the stake actions run their CPI. Any failure reverts the
  whole transaction, writes included.
-/
import LeanSVM
import LeanBunker.Errors
import LeanBunker.State
import LeanBunker.Verifier
import LeanBunker.Action
import LeanBunker.StakeCpi
import LeanBunker.Handlers.Setup
import LeanBunker.Handlers.Vote

open LeanSVM

namespace LeanBunker.Execute

open LeanBunker
open LeanBunker.Action

/-- One `[key_index:u8 sig[666]]` entry of ExecuteWithSigs. -/
abbrev SIG_ENTRY_LEN : UInt64 := 1 + Vote.SIG_LEN

/-- `u64::MAX`: the nonce that cannot be consumed (`ArithmeticOverflow`). -/
abbrev NONCE_MAX : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- How many accounts the action `tag` (≤ 4) takes after `bunker, verifier` (SPEC §6.3). -/
@[inline] def actionAccounts (tag : UInt8) : UInt64 :=
  if tag == TAG_WITHDRAW then 6
  else if tag == TAG_AUTHORIZE_WITHDRAWER then 4
  else if tag == TAG_SET_LOCKUP then 2
  else 0

/-- Number of set bits in the low 8 bits of `v`. -/
@[inline] def popcount8 (v : UInt64) : UInt64 :=
  let bit (i : UInt64) : UInt64 := (v >>> i) &&& 1
  bit 0 + bit 1 + bit 2 + bit 3 + bit 4 + bit 5 + bit 6 + bit 7

/-- `sha256(p[0..len))` into the 32 bytes at `out`, by the `sol_sha256` syscall. -/
@[noinline] def actionHash (p len out : Ptr) : SolanaM Unit := do
  let desc ← stackAlloc 16
  storeU64 desc 0 p
  storeU64 desc 8 len
  let rc ← sha256 desc 1 out
  -- cannot fail for one in-bounds slice
  SolanaM.require (rc == 0) Err.invalidArgument

/-- ReplaceKey: `index < key_count` (`KeyIndexOutOfRange`), then the AddKey key checks
    (`BadPubkey`, `DuplicateKey` against the other present slots) while preparing the raw key at
    `rawPk` straight into slot `index` (`installKey`). `key_present` is unchanged. -/
@[noinline] def replaceKey (verifier : AccountView) (d : Ptr) (index : UInt8) (rawPk : Ptr) :
    SolanaM Unit := do
  let keyCount ← loadU8 d OFF_KEY_COUNT
  if index.toUInt64 >= keyCount.toUInt64 then fail .keyIndexOutOfRange
  installKey verifier d index.toUInt64 rawPk

/-- SetThreshold: `1 ≤ t ≤ key_count` (`BadThreshold`), then store it. -/
@[noinline] def setThreshold (d : Ptr) (t : UInt8) : SolanaM Unit := do
  let keyCount ← loadU8 d OFF_KEY_COUNT
  if t == 0 || t > keyCount then fail .badThreshold
  storeU8 d OFF_THRESHOLD t

/-- The bunker PDA signer into `buf` (`SIGNER_BUF_LEN` bytes), seeds from the bunker's STORED
    `initializer`, `bunker_id` and `bump` (the fields `checkBunker` checked its address
    against, so the signing PDA is exactly this bunker; Rust `Custody::of`). -/
@[inline] def custodySigner (buf : Ptr) (bunker : AccountView) : SolanaM Ptr :=
  let d := AccountView.dataPtr bunker
  writeBunkerSigner buf (d + OFF_INITIALIZER) (d + OFF_BUNKER_ID) (d + OFF_BUMP)

/-- Withdraw `lamports` from the stake account named `stakeKey` to the recipient named
    `recipientKey`. Accounts (`views`, after `bunker, verifier`): stake (w), recipient (w),
    clock, stake_history, withdrawer (s), stake program; checked in Rust `withdraw` order. -/
@[noinline] def runWithdraw (views stakeKey recipientKey lamports : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc SIGNER_BUF_LEN
  let bunker ← loadU64 views 0
  let stake ← loadU64 views 16
  let recipient ← loadU64 views 24
  let clock ← loadU64 views 32
  let history ← loadU64 views 40
  let withdrawer ← loadU64 views 48
  let program ← loadU64 views 56
  StakeCpi.checkNamedWritable stake stakeKey
  StakeCpi.checkNamedWritable recipient recipientKey
  StakeCpi.checkClock clock
  StakeCpi.checkStakeHistory history
  StakeCpi.checkSigner withdrawer
  StakeCpi.checkStakeProgram program
  let signer ← custodySigner buf bunker
  StakeCpi.withdraw stake recipient clock history withdrawer bunker lamports signer

/-- Make `newKey` the withdraw authority of the stake account named `stakeKey`, unless it is the
    bunker itself (`WithdrawerIsBunker`: the quorum alone would then control the stake, SPEC
    I20). Accounts: stake (w), clock, withdrawer (s), stake program; Rust
    `authorize_withdrawer` order. -/
@[noinline] def runAuthorizeWithdrawer (views stakeKey newKey : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc SIGNER_BUF_LEN
  let bunker ← loadU64 views 0
  let stake ← loadU64 views 16
  let clock ← loadU64 views 24
  let withdrawer ← loadU64 views 32
  let program ← loadU64 views 40
  StakeCpi.checkNamedWritable stake stakeKey
  let isBunker ← pubkeyEq newKey (AccountView.keyPtr bunker)
  if isBunker then fail .withdrawerIsBunker
  StakeCpi.checkClock clock
  StakeCpi.checkSigner withdrawer
  StakeCpi.checkStakeProgram program
  let signer ← custodySigner buf bunker
  StakeCpi.authorizeWithdrawer stake clock withdrawer bunker newKey signer

/-- Set the lockup of the stake account named `stakeKey` (fields as decoded: each present iff
    its flag). Accounts: stake (w), stake program; Rust `set_lockup` order. -/
@[noinline] def runSetLockup (views stakeKey : UInt64) (hasUnixTs : Bool) (unixTs : UInt64)
    (hasEpoch : Bool) (epoch : UInt64) (hasCustodian : Bool) (custodian : Ptr) :
    SolanaM Unit := do
  let buf ← stackAlloc SIGNER_BUF_LEN
  let bunker ← loadU64 views 0
  let stake ← loadU64 views 16
  let program ← loadU64 views 24
  StakeCpi.checkNamedWritable stake stakeKey
  StakeCpi.checkStakeProgram program
  let signer ← custodySigner buf bunker
  StakeCpi.setLockup stake bunker hasUnixTs unixTs hasEpoch epoch hasCustodian custodian signer

/-- The stake actions' account checks and CPI, run after the nonce is consumed (Rust
    `run_stake_action`). Every value the CPI uses comes from the decoded (hashed) action bytes;
    the account count is already exact. Key actions: nothing to do. -/
@[inline] def runStakeAction (views : UInt64) (a : ActionView) : SolanaM Unit := do
  if a.tag == TAG_WITHDRAW then
    runWithdraw views a.stake a.target a.lamports
  else if a.tag == TAG_AUTHORIZE_WITHDRAWER then
    runAuthorizeWithdrawer views a.stake a.target
  else if a.tag == TAG_SET_LOCKUP then
    runSetLockup views a.stake a.hasUnixTs a.unixTs a.hasEpoch a.epoch a.hasCustodian a.custodian
  else
    pure ()

/-- Run the authorized action `p[0..len)` and consume the nonce: the shared tail of Execute and
    ExecuteWithSigs once their authority checks passed. `next` is `nonce + 1`, already checked
    for overflow. In `execute.rs` order: unknown tag (`InvalidInstructionData`), exact action
    accounts after `bunker, verifier`, strict decoding, the key action, then `nonce := next`,
    `pending := 0`, `approvals := 0`, then the stake action. -/
@[noinline] def runAction (views n p len next : UInt64) : SolanaM Unit := do
  let bunker ← loadU64 views 0
  let verifier ← loadU64 views 8
  let d := AccountView.dataPtr bunker
  SolanaM.require (len >= 1) Err.invalidInstructionData
  let tag ← loadU8 p 0
  SolanaM.require (tag <= TAG_SET_THRESHOLD) Err.invalidInstructionData
  let want := actionAccounts tag
  SolanaM.require (n >= 2 + want) Err.notEnoughAccountKeys
  SolanaM.require (n <= 2 + want) Err.invalidAccountData
  let a ← Action.decode p len
  if a.tag == TAG_REPLACE_KEY then
    replaceKey verifier d a.index a.rawPk
  else if a.tag == TAG_SET_THRESHOLD then
    setThreshold d a.threshold
  -- Consume the nonce (every signature made at it is now dead) and clear the proposal, before
  -- any CPI. A later failure reverts this with the rest of the transaction.
  storeU64 d OFF_NONCE next
  storeU8 d OFF_PENDING 0
  storeU8 d OFF_APPROVALS 0
  runStakeAction views a

/-- Execute. Accounts: bunker (w), verifier, then the action's accounts. Data after the tag: the
    encoded action. Requires, in order: `pending == 1` (`NoPending`),
    `popcount(approvals & key_present & ((1 << key_count) - 1)) ≥ threshold`
    (`InsufficientApprovals`), `sha256(action) == pending_hash` (`HashMismatch`), `nonce + 1`
    without overflow (`ArithmeticOverflow`); then `runAction`. -/
@[noinline] def execute (views n ixPtr ixLen progId : UInt64) : SolanaM Unit := do
  let hash ← stackAlloc 32
  SolanaM.require (n >= 2) Err.notEnoughAccountKeys
  let bunker ← loadU64 views 0
  let verifier ← loadU64 views 8
  checkVerifier verifier
  Vote.checkVoting bunker progId
  let d := AccountView.dataPtr bunker
  let pending ← loadU8 d OFF_PENDING
  unless pending == 1 do fail .noPending
  -- Only bits of present slots below key_count count (belt and braces: Propose/Approve already
  -- refuse absent slots). UInt64 arithmetic: lean-svm has no UInt8 shift.
  let approvals ← loadU8 d OFF_APPROVALS
  let present ← loadU8 d OFF_KEY_PRESENT
  let keyCount ← loadU8 d OFF_KEY_COUNT
  let threshold ← loadU8 d OFF_THRESHOLD
  let mask := ((1 : UInt64) <<< keyCount.toUInt64) - 1
  let valid := approvals.toUInt64 &&& present.toUInt64 &&& mask
  if popcount8 valid < threshold.toUInt64 then fail .insufficientApprovals
  let p := ixPtr + 1
  let len := ixLen - 1
  actionHash p len hash
  let same ← pubkeyEq hash (d + OFF_PENDING_HASH)
  unless same do fail .hashMismatch
  let nonce ← loadU64 d OFF_NONCE
  SolanaM.require (nonce != NONCE_MAX) Err.arithmeticOverflow
  runAction views n p len (nonce + 1)

/-- Check the `remaining` ExecuteWithSigs entries from `entry` on: each names a present slot
    below `key_count` (`KeyIndexOutOfRange`) not named before (`seen`, `AlreadyApproved`), and
    carries a valid signature by that slot over `msg(program_id, bunker, nonce, hash)` at the
    bunker's CURRENT nonce (`BadSignature`, `Vote.verifySlot`, which reads the nonce from the
    bunker; nothing writes it before every entry has passed). -/
def verifyEntries (bunker verifier progId hash entry remaining seen : UInt64) :
    SolanaM Unit := do
  if _h : remaining = 0 then
    return
  else
    let index ← loadU8 entry 0
    Vote.checkKeyIndex (AccountView.dataPtr bunker) index
    let bit := (1 : UInt64) <<< index.toUInt64
    if seen &&& bit != 0 then fail .alreadyApproved
    Vote.verifySlot bunker verifier progId index hash (entry + 1)
    verifyEntries bunker verifier progId hash (entry + SIG_ENTRY_LEN) (remaining - 1) (seen ||| bit)
termination_by remaining.toNat
decreasing_by
  all_goals
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hpos : 0 < remaining.toNat := by
      have hne : remaining.toNat ≠ 0 := fun hz => _h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
      omega
    change (remaining - 1).toNat < remaining.toNat
    rw [UInt64.toNat_sub_of_le, h1]
    · omega
    · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- ExecuteWithSigs. Accounts: bunker (w), verifier, then the action's accounts. Data after the
    tag: `count:u8`, `count × [key_index:u8 sig[666]]`, then the encoded action. In
    `execute.rs` order: bunker writable (`InvalidArgument`) and owned (`IllegalOwner`); the data
    holds `count` and at least `count · 667` bytes after it (`InvalidInstructionData`); layout,
    address, finalized; `count ≤ key_count` (`InvalidInstructionData`); `count ≥ threshold`
    (`InsufficientApprovals`); `nonce + 1` without overflow (`ArithmeticOverflow`); every entry
    (`verifyEntries`); then `runAction`. -/
@[noinline] def executeWithSigs (views n ixPtr ixLen progId : UInt64) : SolanaM Unit := do
  let hash ← stackAlloc 32
  SolanaM.require (n >= 2) Err.notEnoughAccountKeys
  let bunker ← loadU64 views 0
  let verifier ← loadU64 views 8
  checkVerifier verifier
  -- Rust `check_account` comes before the data is split, the rest of the bunker checks after.
  let w ← AccountView.isWritable bunker
  SolanaM.require w Err.invalidArgument
  let owned ← pubkeyEq (AccountView.ownerPtr bunker) progId
  SolanaM.require owned Err.illegalOwner
  SolanaM.require (ixLen >= 2) Err.invalidInstructionData
  let countByte ← loadU8 ixPtr 1
  let count := countByte.toUInt64
  let sigsLen := count * SIG_ENTRY_LEN
  SolanaM.require (ixLen - 2 >= sigsLen) Err.invalidInstructionData
  Vote.checkVoting bunker progId
  let d := AccountView.dataPtr bunker
  let keyCount ← loadU8 d OFF_KEY_COUNT
  let threshold ← loadU8 d OFF_THRESHOLD
  SolanaM.require (count <= keyCount.toUInt64) Err.invalidInstructionData
  if count < threshold.toUInt64 then fail .insufficientApprovals
  let p := ixPtr + 2 + sigsLen
  let len := ixLen - 2 - sigsLen
  actionHash p len hash
  let nonce ← loadU64 d OFF_NONCE
  SolanaM.require (nonce != NONCE_MAX) Err.arithmeticOverflow
  verifyEntries bunker verifier progId hash (ixPtr + 2) count 0
  runAction views n p len (nonce + 1)

end LeanBunker.Execute
