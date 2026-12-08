/-
  LeanBunker.Proofs.VerifySlotWitness — non-vacuity of
  `verifySlot_ok_only_if_verifier_answered_one`: a concrete state meeting all its hypotheses
  from which `Vote.verifySlot` succeeds (kernel-evaluated; kept apart for build time).
-/
import LeanBunker.Proofs.VerifySlot
import LeanBunker.Proofs.VerdictOriginWitness

open LeanSVM LeanSVM.Verify

namespace LeanBunker.Proofs

open Lib

open VerifierPin VerdictOrigin in
/-- Non-vacuity of `verifySlot_ok_only_if_verifier_answered_one`: from `vState [1]` (the
    `verifier` account `wAcc` with key `VERIFIER_ID`, a return-data handler answering
    `(VERIFIER_ID, [1])` to invocations of `VERIFIER_ID`, stack pointer `0x200001000`), with the
    bunker account at `0x400001000`, `progId` at `0x300000000`, `hash` at `0x300000100`, `sig` at
    `0x300001000` and slot 0, every hypothesis of that theorem holds and `verifySlot` returns
    `.ok ()`; from `vState [0]` (the handler answers `[0]` instead) it fails `BadSignature`.
    Evaluated by the kernel (`decide +kernel`). -/
theorem verifySlot_ok_witness :
    2016 ≤ (vState [1]).stackSp.toNat ∧
    (vState [1]).stackSp.toNat ≤ (AccountView.keyPtr 0x400001000).toNat ∧
    (AccountView.keyPtr 0x400001000).toNat + 32 ≤ 2 ^ 64 ∧
    (vState [1]).stackSp.toNat ≤ (AccountView.dataPtr 0x400001000).toNat ∧
    (AccountView.dataPtr 0x400001000).toNat + 3192 ≤ 2 ^ 64 ∧
    (0 : UInt8) < 3 ∧
    (vState [1]).stackSp.toNat ≤ (0x300000000 : UInt64).toNat ∧
    (0x300000000 : UInt64).toNat + 32 ≤ 2 ^ 64 ∧
    (vState [1]).stackSp.toNat ≤ (0x300000100 : UInt64).toNat ∧
    (0x300000100 : UInt64).toNat + 32 ≤ 2 ^ 64 ∧
    (vState [1]).stackSp.toNat ≤ (0x300001000 : UInt64).toNat ∧
    (0x300001000 : UInt64).toNat + 666 ≤ 2 ^ 64 ∧
    readPubkey (vState [1]) (AccountView.keyPtr wAcc) = verifierKey ∧
    (vState [1]).stackSp.toNat ≤ (AccountView.keyPtr wAcc).toNat ∧
    (AccountView.keyPtr wAcc).toNat + 32 ≤ 2 ^ 64 ∧
    Assumptions.ReturnDataWithinMax (vState [1]).cpiReturnDataHandler ∧
    okVal (Vote.verifySlot 0x400001000 wAcc 0x300000000 0 0x300000100 0x300001000
      (vState [1])) = some () ∧
    errCode (Vote.verifySlot 0x400001000 wAcc 0x300000000 0 0x300000100 0x300001000
      (vState [0])) = some BunkerError.badSignature.code := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    verdictRD_within [1] (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel

end LeanBunker.Proofs
