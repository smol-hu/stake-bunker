/-
  LeanBunker.Spike — throwaway feasibility spike (Task 2; removed in Task 3).

  Exercises the risky pieces of the Lean bunker under lean-svm:
    * a dup-aware account cursor over N accounts (resolved views kept in a stack array),
    * CPI to the pinned `falcon-verify` program + `sol_get_return_data`,
    * a 4-seed PDA signer `[b"bunker", k32, id32, [bump]]` accepted by the system program,
    * reading an account that is serialized as a duplicate of an earlier one.

  Accounts: 0 = `[writable]` output account owned by this program (data >= 1064 B); the rest
  depend on the tag. Output layout: `[0..8)` u64 result, `[8..40)` a pubkey, `[40..)` bytes.

  Tags (ix[0]):
    0 `[0] ‖ prepared_pk[1024] ‖ sig[666] ‖ msg[119]`, accounts `[out, verifier]`:
      CPI Verify, then out[0..8) = return-data length, out[8..40) = return-data program id,
      out[40] = verdict.
    1 `[1] ‖ raw_pk[897]`, accounts `[out, verifier]`: CPI Prepare, then out[0..8) = length,
      out[8..40) = program id, out[40..1064) = prepared key (when returned).
    2 `[2] ‖ k32 ‖ id32 ‖ bump`, accounts `[out, pda (w), system program]`:
      out[8..40) = `create_program_address` of the 4 seeds, then PDA-signed system `Assign`
      of the PDA to this program.
    3 `[3]`, accounts `[out, x, x]` (account 2 duplicates account 1): out[0..8) = lamports of
      account 2 as resolved, out[8..40) = its key, out[40] = 1 if it resolved to account 1's view.
-/
import LeanSVM

open LeanSVM
open LeanSVM.CPI

namespace LeanBunker.Spike

/-- `falcon-verify` (`7kU2N9ZLbjvFLBUnMD3PLQqsD65TAH8JUyzkz7utDymX`) as 4 LE `UInt64` words. -/
abbrev VERIFIER_W0 : UInt64 := 0x90bd3f1be6a64864
abbrev VERIFIER_W1 : UInt64 := 0x047c8b56ebf792bb
abbrev VERIFIER_W2 : UInt64 := 0x4575baa2629f7f99
abbrev VERIFIER_W3 : UInt64 := 0x861b882855f6a3ba

/-- Most accounts the cursor accepts (size of the view array). -/
abbrev MAX_ACCOUNTS : UInt64 := 8

/-- Store the resolved view of every account `i, i+1, ...` (`remaining` of them) at
    `views + 8*i`: a non-duplicate entry is its own view, a duplicate entry (marker = index of
    an earlier account) takes that account's view. Returns the cursor after the accounts. -/
def resolveAccounts (views cursor i remaining : UInt64) : SolanaM Ptr := do
  if h : remaining = 0 then
    return cursor
  else
    let d ← rawLoadU8 cursor
    if d == ABI.nonDupMarker then
      storeU64 views (i * 8) cursor
      let next ← AccountView.nextCursor cursor
      resolveAccounts views next (i + 1) (remaining - 1)
    else
      SolanaM.require (d.toUInt64 < i) Err.invalidAccountData
      let orig ← loadU64 views (d.toUInt64 * 8)
      storeU64 views (i * 8) orig
      resolveAccounts views (cursor + 8) (i + 1) (remaining - 1)
termination_by remaining.toNat
decreasing_by
  all_goals
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hpos : 0 < remaining.toNat := by
      have hne : remaining.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
      omega
    change (remaining - 1).toNat < remaining.toNat
    rw [UInt64.toNat_sub_of_le, h1]
    · omega
    · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- Fail `IncorrectProgramId` unless `acc` is the pinned `falcon-verify` program. -/
@[noinline] def checkVerifier (acc : AccountView) : SolanaM Unit := do
  let k := AccountView.keyPtr acc
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require (w0 == VERIFIER_W0 && w1 == VERIFIER_W1 &&
                   w2 == VERIFIER_W2 && w3 == VERIFIER_W3) Err.incorrectProgramId

/-- CPI to `verifier` (no accounts) with instruction data `data[0..len)`; then copy up to
    `maxLen` bytes of return data to `out + 40`, its program id to `out + 8`, and the full
    return-data length to `out[0..8)`. -/
@[noinline] def invokeVerifier (verifier : AccountView) (data len out maxLen : UInt64) :
    SolanaM Unit := do
  let ix ← stackAlloc 40
  writeInstruction ix (AccountView.keyPtr verifier) ix 0 data len
  let rc ← sysInvokeSignedC ix 0 0 0 0
  SolanaM.require (rc == 0) rc
  let n ← getReturnData (out + 40) maxLen (out + 8)
  storeU64 out 0 n

/-- Tag 0: Verify `[1] ‖ prepared[1024] ‖ sig[666] ‖ msg[119]` (1810 B) built on this frame. -/
@[noinline] def handleVerify (views ixPtr ixLen out : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 1810) Err.invalidInstructionData
  let verifier ← loadU64 views 8
  checkVerifier verifier
  let buf ← stackAlloc 1810
  storeU8 buf 0 1
  memcpy (buf + 1) (ixPtr + 1) 1809
  invokeVerifier verifier buf 1810 out 1

/-- Tag 1: Prepare `[0] ‖ raw[897]` (898 B) built on this frame. -/
@[noinline] def handlePrepare (views ixPtr ixLen out : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 898) Err.invalidInstructionData
  let verifier ← loadU64 views 8
  checkVerifier verifier
  let buf ← stackAlloc 898
  storeU8 buf 0 0
  memcpy (buf + 1) (ixPtr + 1) 897
  invokeVerifier verifier buf 898 out 1024

/-- Tag 2: 4-seed PDA `[b"bunker", k32, id32, [bump]]` derivation and PDA-signed `Assign`. -/
@[noinline] def handlePdaAssign (views ixPtr ixLen out progId : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 66) Err.invalidInstructionData
  let pda ← loadU64 views 8
  let sysProg ← loadU64 views 16
  checkSystemProg sysProg
  -- 40 ix + 16 meta + 56 info + 40 data + 8 "bunker" + 64 seeds + 16 signers = 240 B
  let buf ← stackAlloc 240
  let metas   := buf + 40
  let infos   := buf + 56
  let data    := buf + 112
  let tagSeed := buf + 152
  let seeds   := buf + 160
  let signers := buf + 224
  storeU32 tagSeed 0 0x6b6e7562 -- "bunk"
  storeU16 tagSeed 4 0x7265     -- "er"
  storeU64 seeds 0  tagSeed
  storeU64 seeds 8  6
  storeU64 seeds 16 (ixPtr + 1)
  storeU64 seeds 24 32
  storeU64 seeds 32 (ixPtr + 33)
  storeU64 seeds 40 32
  storeU64 seeds 48 (ixPtr + 65)
  storeU64 seeds 56 1
  storeU64 signers 0 seeds
  storeU64 signers 8 4
  let rcAddr ← createProgramAddress seeds 4 progId (out + 8)
  storeU64 out 0 rcAddr
  storeU32 data 0 1 -- SystemInstruction::Assign
  pubkeyCopy (data + 4) progId
  writeMeta metas pda 1 1
  writeAccountInfo infos pda
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 36
  let rc ← sysInvokeSignedC buf infos 1 signers 1
  SolanaM.require (rc == 0) rc

/-- Tag 3: read account 2 (serialized as a duplicate of account 1) through the views. -/
@[noinline] def handleDup (views out : UInt64) : SolanaM Unit := do
  let a1 ← loadU64 views 8
  let a2 ← loadU64 views 16
  let lamports ← AccountView.lamports a2
  storeU64 out 0 lamports
  pubkeyCopy (out + 8) (AccountView.keyPtr a2)
  storeU8 out 40 (if a1 == a2 then 1 else 0)

def entrypoint (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 1) Err.notEnoughAccountKeys
  SolanaM.require (n <= MAX_ACCOUNTS) Err.invalidArgument
  let views ← stackAlloc 64
  let after ← resolveAccounts views (Input.firstAccount input) 0 n
  let ixLen ← loadU64 after 0
  let ixPtr := after + 8
  let progId := ixPtr + ixLen
  let outAcc ← loadU64 views 0
  let writable ← AccountView.isWritable outAcc
  SolanaM.require writable Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr outAcc) progId
  SolanaM.require owned Err.illegalOwner
  let dlen ← AccountView.dataLen outAcc
  SolanaM.require (dlen >= 1064) Err.accountDataTooSmall
  SolanaM.require (ixLen >= 1) Err.invalidInstructionData
  let out := AccountView.dataPtr outAcc
  let tag ← loadU8 ixPtr 0
  if tag == 0 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    handleVerify views ixPtr ixLen out
  else if tag == 1 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    handlePrepare views ixPtr ixLen out
  else if tag == 2 then
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    handlePdaAssign views ixPtr ixLen out progId
  else if tag == 3 then
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    handleDup views out
  else
    SolanaM.fail Err.invalidInstructionData

end LeanBunker.Spike
