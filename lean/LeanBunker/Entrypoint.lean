/-
  LeanBunker.Entrypoint — the lean-bunker program: tag dispatch over SPEC §6.

  Build: `scripts/w bash scripts/build-lean.sh LeanBunker.Entrypoint LeanBunker.Entrypoint.entrypoint lean_bunker`
-/
import LeanSVM
import LeanBunker.Accounts
import LeanBunker.Handlers.Setup
import LeanBunker.Handlers.Vote
import LeanBunker.Handlers.Execute

open LeanSVM

namespace LeanBunker.Entrypoint

open LeanBunker

def entrypoint (input : Ptr) : SolanaM Unit := do
  let views ← stackAlloc (MAX_ACCOUNTS * 8)
  let (n, ix, progId) ← parseInput input views MAX_ACCOUNTS
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let tag ← loadU8 ix.ptr 0
  if tag == 0 then
    initBunker views n ix.ptr ix.len progId
  else if tag == 1 then
    addKey views n ix.ptr ix.len progId
  else if tag == 2 then
    finalize views n ix.ptr ix.len progId
  else if tag == 3 then
    Vote.propose views n ix.ptr ix.len progId
  else if tag == 4 then
    Vote.approve views n ix.ptr ix.len progId
  else if tag == 5 then
    Execute.execute views n ix.ptr ix.len progId
  else if tag == 6 then
    Execute.executeWithSigs views n ix.ptr ix.len progId
  else
    SolanaM.fail Err.invalidInstructionData

end LeanBunker.Entrypoint
