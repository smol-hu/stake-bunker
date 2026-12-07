/-
  LeanBunker.Handlers.Vote — Propose (tag 3) and Approve (tag 4).

  Same checks, in the same order and with the same errors, as SPEC §6.2 and the Rust
  `program/src/processor/vote.rs`. The one difference: both take the pinned `falcon-verify`
  program as the second account (`bunker, verifier`), checked right after the account count and
  data length, and verify the Falcon signature over CPI. Extra accounts are ignored (SPEC §6).

  The authority is a Falcon-512 signature from the key in the named slot over
  `msg(program_id, bunker, nonce, action_hash)` at the bunker's current nonce; no Solana signer
  is needed. Neither instruction moves `nonce` (SPEC §5).
-/
import LeanSVM
import LeanBunker.Errors
import LeanBunker.State
import LeanBunker.Verifier
import LeanBunker.Message

open LeanSVM

namespace LeanBunker.Vote

open LeanBunker

/-- Falcon-512 signature length in the instruction data (SPEC §2). -/
abbrev SIG_LEN : UInt64 := 666

/-- Fail `BadSignature` unless `sig` (666 bytes) is a valid signature by the key stored in slot
    `index` of `bunker` over the approval message for `hash` at the bunker's current nonce.
    `index` must already be a present slot. Out of line, so its 120-byte message buffer and the
    CPI's Verify buffer sit in their own frames, apart from the callers'. -/
@[noinline] def verifySlot (bunker verifier : AccountView) (progId : Ptr) (index : UInt8)
    (hash sig : Ptr) : SolanaM Unit := do
  let msg ← stackAlloc 120
  let d := AccountView.dataPtr bunker
  let nonce ← loadU64 d OFF_NONCE
  Message.writeApprovalMessage msg progId (AccountView.keyPtr bunker) nonce hash
  let pk := d + OFF_KEYS + index.toUInt64 * KEY_LEN
  let ok ← cpiVerify verifier pk sig msg Message.APPROVAL_MSG_LEN
  unless ok do fail .badSignature

/-- The bunker checks shared by Propose and Approve, in SPEC §6.2 order: `checkBunker`
    (writable, owner, layout, address), then finalized (`NotFinalized`). -/
@[noinline] def checkVoting (bunker : AccountView) (progId : Ptr) : SolanaM Unit := do
  checkBunker bunker progId
  let finalized ← loadU8 (AccountView.dataPtr bunker) OFF_FINALIZED
  unless finalized == 1 do fail .notFinalized

/-- Fail `KeyIndexOutOfRange` unless `index < 3`, `index < key_count` and slot `index` is
    present in the bunker data `d`. -/
@[noinline] def checkKeyIndex (d : Ptr) (index : UInt8) : SolanaM Unit := do
  let i := index.toUInt64
  if i >= MAX_KEYS then fail .keyIndexOutOfRange
  let keyCount ← loadU8 d OFF_KEY_COUNT
  let present ← loadU8 d OFF_KEY_PRESENT
  if i >= keyCount.toUInt64 || (present.toUInt64 >>> i) &&& 1 == 0 then
    fail .keyIndexOutOfRange

/-- Propose. Accounts: bunker (w), verifier. Data after the tag:
    `action_hash[32] key_index:u8 sig[666]`. -/
@[noinline] def propose (views n ixPtr ixLen progId : UInt64) : SolanaM Unit := do
  SolanaM.require (n >= 2) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 1 + 32 + 1 + SIG_LEN) Err.invalidInstructionData
  let bunker ← loadU64 views 0
  let verifier ← loadU64 views 8
  checkVerifier verifier
  checkVoting bunker progId
  let d := AccountView.dataPtr bunker
  let hash := ixPtr + 1
  let index ← loadU8 ixPtr 33
  let sig := ixPtr + 34
  checkKeyIndex d index
  -- UInt64 arithmetic: lean-svm has no UInt8 shift.
  let bit := (1 : UInt64) <<< index.toUInt64
  -- The proposer's approval of this very hash is already counted: nothing to verify.
  let pending ← loadU8 d OFF_PENDING
  let sameHash ← pubkeyEq (d + OFF_PENDING_HASH) hash
  let same := pending == 1 && sameHash
  let approvalsByte ← loadU8 d OFF_APPROVALS
  let approvals := approvalsByte.toUInt64
  if same && approvals &&& bit != 0 then fail .alreadyApproved
  verifySlot bunker verifier progId index hash sig
  if same then
    -- join the pending proposal
    storeU8 d OFF_APPROVALS (approvals ||| bit).toUInt8
  else
    -- replace whatever was pending (and its approvals)
    storeU8 d OFF_PENDING 1
    pubkeyCopy (d + OFF_PENDING_HASH) hash
    storeU8 d OFF_APPROVALS bit.toUInt8
  -- Kept for the layout: while a proposal is pending, proposal_nonce == nonce.
  let nonce ← loadU64 d OFF_NONCE
  storeU64 d OFF_PROPOSAL_NONCE nonce

/-- Approve. Accounts: bunker (w), verifier. Data after the tag: `key_index:u8 sig[666]`. The
    signature is over the pending hash. -/
@[noinline] def approve (views n ixPtr ixLen progId : UInt64) : SolanaM Unit := do
  SolanaM.require (n >= 2) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 1 + 1 + SIG_LEN) Err.invalidInstructionData
  let bunker ← loadU64 views 0
  let verifier ← loadU64 views 8
  checkVerifier verifier
  checkVoting bunker progId
  let d := AccountView.dataPtr bunker
  let index ← loadU8 ixPtr 1
  let sig := ixPtr + 2
  let pending ← loadU8 d OFF_PENDING
  unless pending == 1 do fail .noPending
  checkKeyIndex d index
  -- UInt64 arithmetic: lean-svm has no UInt8 shift.
  let bit := (1 : UInt64) <<< index.toUInt64
  let approvalsByte ← loadU8 d OFF_APPROVALS
  let approvals := approvalsByte.toUInt64
  if approvals &&& bit != 0 then fail .alreadyApproved
  verifySlot bunker verifier progId index (d + OFF_PENDING_HASH) sig
  storeU8 d OFF_APPROVALS (approvals ||| bit).toUInt8

end LeanBunker.Vote
