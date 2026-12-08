/-
  LeanBunker.AxiomCensus — the axiom census of the `LeanBunker` library (run by
  `scripts/check-axioms.sh` from `lean/`). Not imported by `LeanBunker.lean`, so not part of the
  library build; it imports the library root, and the `LeanBunkerTest` library stays out.

  It fails (an error, so `lean` exits non-zero) unless:
  1. every `.lean` file under `LeanBunker/` (except this one) is a module imported here, so no
     proof module can escape the census by not being imported by the root;
  2. EVERY declaration (theorem, definition, axiom, any namespace or visibility) defined in a
     `LeanBunker.*` module depends on no axiom outside `[propext, Classical.choice, Quot.sound]`
     (as `#print axioms` computes them; this catches `sorryAx` from an unfinished proof, the
     `ofReduceBool` of compiled evaluation, `trustCompiler`, and any declared axiom, which
     depends on itself);
  3. the headline theorems (last name component `I<digit>...` or `trace_...`, or any theorem
     declared directly in namespace `LeanBunker.Proofs`; helper lemmas live in sub-namespaces)
     in those modules are EXACTLY `expectedHeadline`: none missing, none extra.
  It also fails if it finds no source file at all (it walks `LeanBunker/` relative to the
  current directory, so it must be run from `lean/`).
  It prints one `AXIOMS` line per headline theorem and a summary line.

  To add theorems (for example a new module under `Proofs/`): import the module from
  `LeanBunker.lean` and add the headline names to `expectedHeadline`.
-/
import Lean
import LeanBunker

open Lean Elab Command

/-- The headline theorems, exactly. Extend when adding theorems. -/
def expectedHeadline : List Name := [
  -- Model/Theorems.lean
  `LeanBunker.Model.I1_execute_needs_quorum,
  `LeanBunker.Model.I2_oneshot_needs_threshold_valid_distinct,
  `LeanBunker.Model.I3_slot_counts_once,
  `LeanBunker.Model.I3_present_keys_distinct,
  `LeanBunker.Model.I3_init_keys_distinct,
  `LeanBunker.Model.I5_nonce_only_on_execution,
  `LeanBunker.Model.I5_failure_changes_nothing,
  `LeanBunker.Model.I5_nonce_bound,
  `LeanBunker.Model.I5_proposal_nonce,
  `LeanBunker.Model.I7_propose_join_or_replace,
  `LeanBunker.Model.I8_execution_completes,
  `LeanBunker.Model.I15_init_bounds,
  `LeanBunker.Model.I15_finalize_checks_bounds,
  `LeanBunker.Model.I15_threshold_bounds_preserved,
  `LeanBunker.Model.I16_setup_gate,
  `LeanBunker.Model.I16_frozen_after_finalize,
  `LeanBunker.Model.I16_only_executions_change_keys,
  `LeanBunker.Model.I16_key_changes_by_action,
  `LeanBunker.Model.I17_finalized_gate,
  `LeanBunker.Model.I17_key_index_in_range,
  -- Model/Trace.lean
  `LeanBunker.Model.trace_nonce_eq_executions,
  `LeanBunker.Model.trace_nonce_monotone,
  `LeanBunker.Model.I6_no_signature_across_executions,
  `LeanBunker.Model.I8_oneshot_survives_interleaving,
  `LeanBunker.Model.trace_invariants,
  -- Proofs/VerifierPin.lean
  `LeanBunker.Proofs.checkVerifier_ok,
  `LeanBunker.Proofs.cpiVerify_pinned,
  `LeanBunker.Proofs.cpiPrepare_pinned,
  `LeanBunker.Proofs.verify_cpi_targets_pinned_verifier,
  `LeanBunker.Proofs.cpiVerify_true_only_after_checks,
  -- Proofs/VerifierPinWitness.lean
  `LeanBunker.Proofs.cpiVerify_reaches_verifier_cpi,
  `LeanBunker.Proofs.cpiPrepare_reaches_verifier_cpi,
  -- Proofs/CpiRequest.lean
  `LeanBunker.Proofs.cpiVerify_factors_at_cpi,
  `LeanBunker.Proofs.cpiPrepare_factors_at_cpi,
  -- Proofs/VerdictOrigin.lean
  `LeanBunker.Proofs.cpiVerify_true_verifier_answer,
  `LeanBunker.Proofs.cpiVerify_true_only_if_verifier_answered_one,
  `LeanBunker.Proofs.cpiPrepare_true_verifier_answer,
  -- Proofs/VerdictOriginWitness.lean
  `LeanBunker.Proofs.cpiVerify_verdict_follows_verifier_answer,
  `LeanBunker.Proofs.cpiPrepare_result_follows_verifier_answer,
  `LeanBunker.Proofs.cpiVerify_rejects_wrong_return_program_id,
  `LeanBunker.Proofs.cpiVerify_verdict_follows_request_bytes,
  `LeanBunker.Proofs.cpiVerify_inputs_above_witness,
  -- Proofs/Custody.lean
  `LeanBunker.Proofs.execute_no_cpi_unless_authorized,
  `LeanBunker.Proofs.executeWithSigs_no_cpi_below_threshold,
  -- Proofs/Nonce.lean
  `LeanBunker.Proofs.execute_success_bumps_nonce,
  -- Proofs/VerifySlot.lean
  `LeanBunker.Proofs.verifySlot_ok_only_if_verifier_answered_one,
  -- Proofs/VerifySlotWitness.lean
  `LeanBunker.Proofs.verifySlot_ok_witness,
  -- Proofs/VerifySlotHandlers.lean
  `LeanBunker.Proofs.approve_ok_only_if_verifier_answered_one,
  `LeanBunker.Proofs.propose_ok_only_if_verifier_answered_one
]

/-- Whether `n` is a headline theorem name: last component `I<digit>...` or `trace_...`, or
    declared directly in `LeanBunker.Proofs` (the layer-② theorems). -/
def isHeadline (n : Name) : Bool :=
  match n with
  | .str p s =>
    (match s.toList with
     | 'I' :: c :: _ => c.isDigit
     | _ => false) || s.startsWith "trace_" || p == `LeanBunker.Proofs
  | _ => false

/-- The module name of a `.lean` file path relative to `lean/` (`LeanBunker/Model/Step.lean` ↦
    `LeanBunker.Model.Step`). -/
def moduleOfPath (p : System.FilePath) : Name :=
  let parts := (p.withExtension "").components.filter (· ≠ ".")
  parts.foldl (fun acc c => Name.str acc c) Name.anonymous

elab "#axiom_census" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let lib : Name := `LeanBunker
  let self : Name := `LeanBunker.AxiomCensus
  -- 1. every source file of the library is imported
  let files ← liftM (m := IO) (System.FilePath.walkDir "LeanBunker")
  let imported := env.header.moduleNames
  let mut nFiles : Nat := 0
  let mut bad : Nat := 0
  for f in files do
    if f.extension == some "lean" then
      let m := moduleOfPath f
      unless m == self do
        nFiles := nFiles + 1
        unless imported.contains m do
          bad := bad + 1
          logError m!"NOT IMPORTED {m} ({f}): import it from LeanBunker.lean"
  if nFiles == 0 then
    bad := bad + 1
    logError m!"NO SOURCE FILES found under LeanBunker/ (run from lean/)"
  -- 2. every declaration of a LeanBunker.* module
  let inLib (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx =>
      match imported[idx.toNat]? with
      | some m => lib.isPrefixOf m
      | none => false
    | none => false
  let decls := env.constants.fold (init := (#[] : Array (Name × Bool))) fun acc n ci =>
    if inLib n then
      acc.push (n, match ci with | .thmInfo _ => true | _ => false)
    else acc
  let decls := decls.qsort (fun a b => a.1.toString < b.1.toString)
  let mut headline : Array Name := #[]
  let mut nThm : Nat := 0
  for (n, isThm) in decls do
    let axs ← liftCoreM (collectAxioms n)
    let extra := axs.toList.filter (fun a => !allowed.contains a)
    if isThm then
      nThm := nThm + 1
      if isHeadline n then
        headline := headline.push n
        logInfo m!"AXIOMS {n}: {axs.toList}"
    unless extra.isEmpty do
      bad := bad + 1
      logError m!"DISALLOWED {n}: {extra}"
  -- 3. exactly the expected headline theorems
  for n in expectedHeadline do
    unless headline.contains n do
      bad := bad + 1
      logError m!"MISSING headline theorem {n}"
  for n in headline do
    unless expectedHeadline.contains n do
      bad := bad + 1
      logError m!"UNEXPECTED headline theorem {n}: add it to expectedHeadline"
  if bad == 0 then
    logInfo m!"CENSUS PASS: {nFiles} source files all imported; {decls.size} declarations \
      ({nThm} theorems) in LeanBunker modules, all axioms within \
      [propext, Classical.choice, Quot.sound]; {headline.size} headline theorems = expected"
  else
    logError m!"CENSUS FAIL: {bad} problems"

#axiom_census
