/-
  LeanBunker.AxiomCensus — the axiom census of the Lean proofs (run by `scripts/check-axioms.sh`).

  Not imported by `LeanBunker.lean`, so not part of the library build. For EVERY theorem under the
  `LeanBunker` namespace in the modules imported below, it collects the axioms it depends on (as
  `#print axioms` does) and fails (an error, so `lean` exits non-zero) if any is outside
  `[propext, Classical.choice, Quot.sound]` (so `sorryAx`, `Lean.ofReduceBool` (compiled
  evaluation), `Lean.trustCompiler` or a custom axiom all fail). It prints one `AXIOMS` line per
  headline theorem (last name component `I<digit>...` or `trace_...`) and a summary line.

  To add theorems (Task 9's `Proofs/`): import their module here. Name headline theorems
  `I<n>_...` or `trace_...` and raise `MIN_HEADLINE` in `scripts/check-axioms.sh`.
-/
import Lean
import LeanBunker.Model.Trace
import LeanBunker.Model.Witness

open Lean Elab Command

/-- Whether `n` is a headline theorem name: last component `I<digit>...` or `trace_...`. -/
def isHeadline (n : Name) : Bool :=
  match n with
  | .str _ s =>
    (match s.toList with
     | 'I' :: c :: _ => c.isDigit
     | _ => false) || s.startsWith "trace_"
  | _ => false

elab "#axiom_census" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let thms := env.constants.fold (init := (#[] : Array Name)) fun acc n ci =>
    match ci with
    | .thmInfo _ => if (`LeanBunker).isPrefixOf n then acc.push n else acc
    | _ => acc
  let thms := thms.qsort (fun a b => a.toString < b.toString)
  let mut headline : Nat := 0
  let mut bad : Nat := 0
  for n in thms do
    let axs ← liftCoreM (collectAxioms n)
    let extra := axs.toList.filter (fun a => !allowed.contains a)
    if isHeadline n then
      headline := headline + 1
      logInfo m!"AXIOMS {n}: {axs.toList}"
    unless extra.isEmpty do
      bad := bad + 1
      logError m!"DISALLOWED {n}: {extra}"
  if bad == 0 then
    logInfo m!"CENSUS PASS: {thms.size} theorems under LeanBunker, {headline} headline, all axioms within [propext, Classical.choice, Quot.sound]"
  else
    logError m!"CENSUS FAIL: {bad} theorems with disallowed axioms"

#axiom_census
