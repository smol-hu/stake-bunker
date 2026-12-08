/-
  LeanBunker.Proofs.VerdictOriginWitness — non-vacuity of the verdict-origin theorems
  (`cpiVerify_true_verifier_answer`, `cpiVerify_true_only_if_verifier_answered_one`,
  `cpiPrepare_true_verifier_answer`), all kernel-evaluated (`decide +kernel`; kept apart for
  build time):
  * `cpiVerify_verdict_follows_verifier_answer`: a state meeting their hypotheses whose
    return-data handler answers `[1]` for `VERIFIER_ID` makes `cpiVerify` return `true`; one
    answering `[0]` makes it return `false`;
  * `cpiPrepare_result_follows_verifier_answer`: likewise for `cpiPrepare` (1024 bytes / none);
  * `cpiVerify_rejects_wrong_return_program_id`: `[1]` from the wrong program id is an error;
  * `cpiVerify_verdict_follows_request_bytes`: a handler that answers by the request's first key
    byte makes the verdict follow the key input;
  * `cpiVerify_inputs_above_witness`: the same, from a state that also meets
    `VerifyInputsAbove` (key, signature and a 4-byte message all above the stack pointer), so
    the request-bytes conjunct's premise holds and its conclusion is what drives the verdict.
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

/-- A return-data model answering `(pid, [1])` to invocations whose program id is `VERIFIER_ID`. -/
def pidRD (pid : List UInt8) :
    (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8) := fun mem inv =>
  if memReadPubkey mem inv.progKeyPtr = verifierKey then some (pid, [1]) else none

/-- A return-data model that looks at the request: to an invocation whose program id is
    `VERIFIER_ID` it answers `VERIFIER_ID` with `[1]` if the request's data byte 1 (the first
    key byte, for a Verify request) is `0x2a`, and with `[0]` otherwise. -/
def keyByteRD : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8) :=
  fun mem inv =>
    if memReadPubkey mem inv.progKeyPtr = verifierKey then
      some (pubkeyToBytes verifierKey, if mem (inv.dataPtr + 1) = 0x2a then [1] else [0])
    else none

/-- `wState` and the rc-0 callee, with return data `pidRD pid`. -/
def pidState (pid : List UInt8) : SvmState :=
  { withH wState (pinH 0 1) with cpiReturnDataHandler := pidRD pid }

/-- `wState` with byte `b` at the key input `0x300000000`, the rc-0 callee, and `keyByteRD`. -/
def keyState (b : UInt8) : SvmState :=
  { withH (wState.writeU8 0x300000000 b) (pinH 0 1) with cpiReturnDataHandler := keyByteRD }

theorem keyByteRD_within : Assumptions.ReturnDataWithinMax keyByteRD := by
  intro mem inv pid rdata h
  unfold keyByteRD at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    split <;> decide
  · cases h

end VerdictOrigin

open VerifierPin VerdictOrigin in
/-- The program id is checked: a return-data handler answering `[1]` to `VERIFIER_ID` but with
    program id 32 zero bytes (not `VERIFIER_ID`) makes `cpiVerify` fail with
    `InvalidAccountData` (it returns neither `true` nor `false`). Evaluated by the kernel. -/
theorem cpiVerify_rejects_wrong_return_program_id :
    errCode (cpiVerify wAcc 0x300000000 0x300001000 0 0 (pidState (List.replicate 32 0))) =
      some Err.invalidAccountData := by
  decide +kernel

open VerifierPin VerdictOrigin in
/-- The verdict follows the answer about the actual request: with `keyByteRD`, which answers
    `[1]` only if the request's first key byte is `0x2a`, `cpiVerify` returns `true` when the key
    input (at `0x300000000`) starts with `0x2a` and `false` when it starts with 0. Evaluated by
    the kernel. -/
theorem cpiVerify_verdict_follows_request_bytes :
    okVal (cpiVerify wAcc 0x300000000 0x300001000 0 0 (keyState 0x2a)) = some true ∧
    okVal (cpiVerify wAcc 0x300000000 0x300001000 0 0 (keyState 0)) = some false := by
  refine ⟨?_, ?_⟩
  · decide +kernel
  · decide +kernel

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

open VerifierPin VerdictOrigin in
/-- Non-vacuity of the request-bytes conjunct of `cpiVerify_true_verifier_answer` /
    `cpiVerify_true_only_if_verifier_answered_one`: `keyState 0x2a` meets all their hypotheses
    (`hkey`, `hlo`, `hnw`, `hsp`, `hmax`) and also `VerifyInputsAbove` for key `0x300000000`,
    signature `0x300001000` and a 4-byte message at `0x300002000` (all above the stack pointer
    `0x200001000`). So those theorems state that the request's data byte 1 is the key input's
    first byte. With `keyByteRD`, which answers `[1]` only when that byte is `0x2a`, `cpiVerify`
    returns `true` from `keyState 0x2a` and `false` from `keyState 0`. Evaluated by the
    kernel. -/
theorem cpiVerify_inputs_above_witness :
    readPubkey (keyState 0x2a) (AccountView.keyPtr wAcc) = verifierKey ∧
    (keyState 0x2a).stackSp.toNat ≤ (AccountView.keyPtr wAcc).toNat ∧
    (AccountView.keyPtr wAcc).toNat + 32 ≤ 2 ^ 64 ∧ 1896 ≤ (keyState 0x2a).stackSp.toNat ∧
    Assumptions.ReturnDataWithinMax (keyState 0x2a).cpiReturnDataHandler ∧
    VerifyInputsAbove (keyState 0x2a) 0x300000000 0x300001000 0x300002000 4 ∧
    okVal (cpiVerify wAcc 0x300000000 0x300001000 0x300002000 4 (keyState 0x2a)) = some true ∧
    okVal (cpiVerify wAcc 0x300000000 0x300001000 0x300002000 4 (keyState 0)) = some false := by
  refine ⟨by decide +kernel, by decide, by decide, by decide, keyByteRD_within, ?_, ?_, ?_⟩
  · unfold VerifyInputsAbove; decide
  · decide +kernel
  · decide +kernel

end LeanBunker.Proofs
