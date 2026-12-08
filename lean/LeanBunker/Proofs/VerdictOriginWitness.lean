/-
  LeanBunker.Proofs.VerdictOriginWitness — non-vacuity of `cpiVerify_true_verifier_answer` /
  `cpiVerify_true_only_if_verifier_answered_one`: a concrete state meeting their hypotheses whose
  return-data handler answers `[1]` for `VERIFIER_ID` makes `cpiVerify` return `true`, and one
  answering `[0]` makes it return `false`; likewise for `cpiPrepare_true_verifier_answer`
  (kernel-evaluated; kept apart for build time).
-/
import LeanBunker.Proofs.VerdictOrigin
import LeanBunker.Proofs.VerifierPinWitness

open LeanSVM LeanSVM.Verify

namespace LeanBunker.Proofs

open Lib

namespace VerdictOrigin

open VerifierPin

/-- The result of a step, if it succeeded. -/
def okVal {α : Type} : SvmStep α → Option α
  | .ok a _ => some a
  | .err _ _ => none

/-- A return-data model answering `(VERIFIER_ID's 32 bytes, d)` to invocations whose program id
    is `VERIFIER_ID`, and no return data to all others. -/
def verdictRD (d : List UInt8) :
    (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8) := fun mem inv =>
  if memReadPubkey mem inv.progKeyPtr = verifierKey then some (pubkeyToBytes verifierKey, d)
  else none

/-- Witness state: `wState` (the `verifier` account's key is `VERIFIER_ID`), a callee that
    returns 0 to `VERIFIER_ID` (1 elsewhere) and changes no memory, and return data
    `verdictRD d`. -/
def vState (d : List UInt8) : SvmState :=
  { withH wState (pinH 0 1) with cpiReturnDataHandler := verdictRD d }

theorem verdictRD_within (d : List UInt8) (hd : d.length ≤ 1024) :
    Assumptions.ReturnDataWithinMax (verdictRD d) := by
  intro mem inv pid rdata h
  unfold verdictRD at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hd
  · cases h

end VerdictOrigin

open VerifierPin VerdictOrigin in
/-- Non-vacuity of `cpiVerify_true_verifier_answer` and
    `cpiVerify_true_only_if_verifier_answered_one`: `vState [1]` meets all their hypotheses
    (`hkey`, `hlo`, `hnw`, `hsp`, `hmax`) and `cpiVerify` from it returns `true`; from
    `vState [0]`, which differs only in the return-data handler's answer to `VERIFIER_ID`
    (`[0]` instead of `[1]`), it returns `false`. So the verdict follows the answer the
    return-data handler gives to the CPI to `VERIFIER_ID`. Evaluated by the kernel
    (`decide +kernel`). -/
theorem cpiVerify_verdict_follows_verifier_answer :
    readPubkey (vState [1]) (AccountView.keyPtr wAcc) = verifierKey ∧
    (vState [1]).stackSp.toNat ≤ (AccountView.keyPtr wAcc).toNat ∧
    (AccountView.keyPtr wAcc).toNat + 32 ≤ 2 ^ 64 ∧ 1896 ≤ (vState [1]).stackSp.toNat ∧
    Assumptions.ReturnDataWithinMax (vState [1]).cpiReturnDataHandler ∧
    okVal (cpiVerify wAcc 0x300000000 0x300001000 0 0 (vState [1])) = some true ∧
    okVal (cpiVerify wAcc 0x300000000 0x300001000 0 0 (vState [0])) = some false := by
  refine ⟨by decide, by decide, by decide, by decide, verdictRD_within [1] (by decide), ?_, ?_⟩
  · decide +kernel
  · decide +kernel

open VerifierPin VerdictOrigin in
/-- Non-vacuity of `cpiPrepare_true_verifier_answer`: `vState` meets its hypotheses (`hnw` as
    above); answering 1024 bytes to `VERIFIER_ID`, `cpiPrepare` returns `true`; answering no
    data, it returns `false`. Evaluated by the kernel. -/
theorem cpiPrepare_result_follows_verifier_answer :
    readPubkey (vState (List.replicate 1024 7)) (AccountView.keyPtr wAcc) = verifierKey ∧
    (vState (List.replicate 1024 7)).stackSp.toNat ≤ (AccountView.keyPtr wAcc).toNat ∧
    976 ≤ (vState (List.replicate 1024 7)).stackSp.toNat ∧
    okVal (cpiPrepare wAcc 0x300000000 0x300001000 (vState (List.replicate 1024 7))) =
      some true ∧
    okVal (cpiPrepare wAcc 0x300000000 0x300001000 (vState [])) = some false := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · decide +kernel
  · decide +kernel

end LeanBunker.Proofs
