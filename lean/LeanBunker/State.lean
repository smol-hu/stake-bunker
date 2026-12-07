/-
  LeanBunker.State — the 3192-byte bunker account (SPEC §3) and its common checks.
-/
import LeanSVM
import LeanBunker.Errors
import LeanBunker.Signer

open LeanSVM

namespace LeanBunker

/-! Byte offsets inside the bunker account data (SPEC §3, `program/src/state.rs`). -/
abbrev OFF_DISC           : UInt64 := 0
abbrev OFF_BUMP           : UInt64 := 1
abbrev OFF_FINALIZED      : UInt64 := 2
abbrev OFF_THRESHOLD      : UInt64 := 3
abbrev OFF_KEY_COUNT      : UInt64 := 4
abbrev OFF_KEY_PRESENT    : UInt64 := 5
abbrev OFF_PENDING        : UInt64 := 6
abbrev OFF_APPROVALS      : UInt64 := 7
abbrev OFF_INITIALIZER    : UInt64 := 8
abbrev OFF_BUNKER_ID      : UInt64 := 40
abbrev OFF_NONCE          : UInt64 := 72
abbrev OFF_PENDING_HASH   : UInt64 := 80
abbrev OFF_KEYS           : UInt64 := 112
abbrev KEY_LEN            : UInt64 := 1024
abbrev OFF_PROPOSAL_NONCE : UInt64 := 3184
abbrev BUNKER_LEN         : UInt64 := 3192

/-- Account discriminator (SPEC §2). -/
abbrev DISCRIMINATOR : UInt8 := 1
/-- Most key slots (SPEC §2). -/
abbrev MAX_KEYS : UInt64 := 3

/-- The bunker account checks shared by every instruction after InitBunker, in SPEC §3/§6 order:
    writable (`InvalidArgument`), owned by this program (`IllegalOwner`), `BUNKER_LEN` bytes with
    discriminator 1 (`InvalidAccountData`), and its address equal to the PDA re-derived from the
    stored `initializer`, `bunker_id` and `bump` (`AccountMismatch`). -/
@[noinline] def checkBunker (acc : AccountView) (progId : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc (SIGNER_BUF_LEN + 32)
  let w ← AccountView.isWritable acc
  SolanaM.require w Err.invalidArgument
  let owned ← pubkeyEq (AccountView.ownerPtr acc) progId
  SolanaM.require owned Err.illegalOwner
  let len ← AccountView.dataLen acc
  let d := AccountView.dataPtr acc
  SolanaM.require (len == BUNKER_LEN) Err.invalidAccountData
  let disc ← loadU8 d OFF_DISC
  SolanaM.require (disc == DISCRIMINATOR) Err.invalidAccountData
  let _ ← writeBunkerSigner buf (d + OFF_INITIALIZER) (d + OFF_BUNKER_ID) (d + OFF_BUMP)
  let addr := buf + SIGNER_BUF_LEN
  let rc ← createProgramAddress (buf + SIGNER_SEEDS_OFF) 4 progId addr
  -- rc ≠ 0: the stored bump gives no valid PDA, so this cannot be the bunker's address.
  if rc != 0 then fail .accountMismatch
  let same ← pubkeyEq addr (AccountView.keyPtr acc)
  unless same do fail .accountMismatch

end LeanBunker
