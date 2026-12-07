/-
  LeanBunker.Proofs.VerifierPinWitness — non-vacuity of `verify_cpi_targets_pinned_verifier`:
  a concrete state where `cpiVerify` / `cpiPrepare` really reach a CPI to `VERIFIER_ID`
  (kernel-evaluated; kept apart from `VerifierPin` for build time).
-/
import LeanBunker.Proofs.VerifierPin

open LeanSVM LeanSVM.Verify

namespace LeanBunker.Proofs

open Lib

namespace VerifierPin

/-- The error code of a step, if it failed. -/
def errCode {α : Type} : SvmStep α → Option UInt64
  | .ok _ _ => none
  | .err c _ => some c

/-- Witness account (at `ACC_MEM_LO`). -/
def wAcc : AccountView := 0x400000000

/-- Witness state: zero memory except the account's key, which is `VERIFIER_ID`; the default
    stack pointer `0x200001000`. -/
def wState : SvmState :=
  let k := AccountView.keyPtr wAcc
  (((({ mem := fun _ => 0 } : SvmState).writeU64 k VERIFIER_ID.1).writeU64 (k + 8)
    VERIFIER_ID.2.1).writeU64 (k + 16) VERIFIER_ID.2.2.1).writeU64 (k + 24) VERIFIER_ID.2.2.2

/-- A callee model answering `rcV` to invocations whose program id is `VERIFIER_ID` and `rcO` to
    all others, changing no memory. -/
def pinH (rcV rcO : UInt64) : Handler := fun mem inv =>
  if memReadPubkey mem inv.progKeyPtr = verifierKey then (rcV, mem) else (rcO, mem)

theorem pinH_agree (a b c : UInt64) :
    Agree (fun mem inv => memReadPubkey mem inv.progKeyPtr ≠ verifierKey) (pinH a c) (pinH b c) :=
  fun _ _ hne => by simp [pinH, hne]

theorem wState_key : readPubkey wState (AccountView.keyPtr wAcc) = verifierKey := by decide

theorem wState_sp : wState.stackSp.toNat ≤ (AccountView.keyPtr wAcc).toNat ∧
    (AccountView.keyPtr wAcc).toNat + 32 ≤ 2 ^ 64 ∧ 1896 ≤ wState.stackSp.toNat := by decide

theorem errCode_ne {α : Type} {r1 r2 : SvmStep α} (h : errCode r1 ≠ errCode r2) (h' : Handler) :
    stepH r1 h' ≠ stepH r2 h' := by
  intro e; apply h
  cases r1 <;> cases r2 <;> simp_all [stepH, errCode]

end VerifierPin

open VerifierPin in
/-- Non-vacuity of `verify_cpi_targets_pinned_verifier` for `cpiVerify`: at `wState`, which
    meets its hypotheses (`wState_key`, `wState_sp`), two handlers that differ only on
    invocations whose program id is `VERIFIER_ID` (answer 9 vs 7 there, 1 elsewhere) give
    different outcomes (the CPI's nonzero answer is `cpiVerify`'s error code), so `cpiVerify`
    reaches a CPI to `VERIFIER_ID`. Evaluated by the kernel (`decide +kernel`). -/
theorem cpiVerify_reaches_verifier_cpi :
    Agree (fun mem inv => memReadPubkey mem inv.progKeyPtr ≠ verifierKey) (pinH 9 1) (pinH 7 1) ∧
    stepH (cpiVerify wAcc 0x300000000 0x300001000 0 0 (withH wState (pinH 9 1)))
        defaultCpiHandler ≠
      stepH (cpiVerify wAcc 0x300000000 0x300001000 0 0 (withH wState (pinH 7 1)))
        defaultCpiHandler := by
  refine ⟨pinH_agree 9 7 1, errCode_ne ?_ _⟩
  have h9 : errCode (cpiVerify wAcc 0x300000000 0x300001000 0 0 (withH wState (pinH 9 1))) =
      some 9 := by decide +kernel
  have h7 : errCode (cpiVerify wAcc 0x300000000 0x300001000 0 0 (withH wState (pinH 7 1))) =
      some 7 := by decide +kernel
  rw [h9, h7]; decide

open VerifierPin in
/-- Non-vacuity for `cpiPrepare` (as `cpiVerify_reaches_verifier_cpi`). -/
theorem cpiPrepare_reaches_verifier_cpi :
    Agree (fun mem inv => memReadPubkey mem inv.progKeyPtr ≠ verifierKey) (pinH 9 1) (pinH 7 1) ∧
    stepH (cpiPrepare wAcc 0x300000000 0x300001000 (withH wState (pinH 9 1)))
        defaultCpiHandler ≠
      stepH (cpiPrepare wAcc 0x300000000 0x300001000 (withH wState (pinH 7 1)))
        defaultCpiHandler := by
  refine ⟨pinH_agree 9 7 1, errCode_ne ?_ _⟩
  have h9 : errCode (cpiPrepare wAcc 0x300000000 0x300001000 (withH wState (pinH 9 1))) =
      some 9 := by decide +kernel
  have h7 : errCode (cpiPrepare wAcc 0x300000000 0x300001000 (withH wState (pinH 7 1))) =
      some 7 := by decide +kernel
  rw [h9, h7]; decide

end LeanBunker.Proofs
