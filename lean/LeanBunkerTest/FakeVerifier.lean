/-
  LeanBunkerTest.FakeVerifier — TEST FIXTURE ONLY, never deployed. A stand-in for
  `falcon-verify` that answers a Verify request with malformed return data, so tests can load it
  at the pinned verifier address and check that `cpiVerify` refuses every verdict other than
  `[1]` / `[0]` (`program/tests/lean_only.rs`, `verdict_other_than_one_or_zero_is_refused`).

  The answer is picked by the first signature byte of the Verify data
  `[1] ‖ prepared[1024] ‖ sig[666] ‖ msg`, i.e. data byte 1025:
    0 → no return data, 1 → `[2]`, 2 → `[1, 1]` (two bytes), 3 → `[1]` (says "valid").
  Anything else (including a short request) fails `InvalidInstructionData`.

  It lives in the separate `LeanBunkerTest` library (lean/lakefile.toml), so nothing in the
  `LeanBunker` library (the program and its proofs) imports it.

  Build: `scripts/w bash scripts/build-lean.sh LeanBunkerTest.FakeVerifier LeanBunkerTest.FakeVerifier.entrypoint fake_verifier`
-/
import LeanSVM
import LeanBunker.Accounts

open LeanSVM

namespace LeanBunkerTest.FakeVerifier

open LeanBunker

def entrypoint (input : Ptr) : SolanaM Unit := do
  let views ← stackAlloc 8
  let out ← stackAlloc 8
  let (_, ix, _) ← parseInput input views 1
  SolanaM.require (ix.len >= 1026) Err.invalidInstructionData
  let mode ← loadU8 ix.ptr 1025
  storeU8 out 1 1
  if mode == 0 then
    return
  else if mode == 1 then
    storeU8 out 0 2
    setReturnData out 1
  else if mode == 2 then
    storeU8 out 0 1
    setReturnData out 2
  else if mode == 3 then
    storeU8 out 0 1
    setReturnData out 1
  else
    SolanaM.fail Err.invalidInstructionData

end LeanBunkerTest.FakeVerifier
