/-
  LeanBunker.Model.Witness — non-vacuity: concrete runs of the model with a concrete oracle,
  checked by `decide` / `rfl` in the kernel. They show that every hypothesis the theorems put on
  a successful step can actually hold (setup, propose, approve, Execute, ExecuteWithSigs all
  succeed on a reachable state) and that the attacks the theorems rule out are rejected with the
  SPEC's errors.

  Concrete world `W`: keys, raw keys, hashes, action bytes and addresses are `Nat`; a signature
  is the triple `(key, nonce, hash)` it signs, and `valid` accepts exactly that triple (a toy
  unforgeable scheme: only the holder of `k` is supposed to produce `(k, n, h)`); the
  signature `(7, 7, 7)` makes the verify CPI itself fail (`InvalidAccountData`, as for malformed
  return data). Raw key `0` does not decode; raw key `7` makes the prepare CPI fail (error code
  9); raw key `r` otherwise prepares to `r + 100`. `sha` is the identity. Action bytes:
  `1` = a stake action, `2` = SetThreshold 3, `3` = ReplaceKey slot 0 with raw 50, anything else
  is malformed. The context is a `Bool`: whether the stake CPI succeeds.
-/
import LeanBunker.Model.Step

namespace LeanBunker.Model.Witness

open LeanBunker.Model

/-- The concrete world. -/
abbrev W : Sorts where
  Key := Nat
  Raw := Nat
  Hash := Nat
  Sig := Nat × Nat × Nat
  Bytes := Nat
  Ctx := Bool
  Addr := Nat
  decKey := inferInstanceAs (DecidableEq Nat)
  decHash := inferInstanceAs (DecidableEq Nat)
  decAddr := inferInstanceAs (DecidableEq Nat)

/-- The concrete oracle (see the module doc). -/
def o : Oracle W where
  valid k n h σ :=
    if (σ : Nat × Nat × Nat) = (7, 7, 7) then .error (.builtin .invalidAccountData)
    else .ok (decide (σ = ((k, n, h) : Nat × Nat × Nat)))
  prepare r :=
    if (r : Nat) = 7 then .error (.builtin (.other 9))
    else if (r : Nat) = 0 then .ok none else .ok (some ((r : Nat) + 100))
  sha b := (b : Nat)
  parse b _ :=
    if (b : Nat) = 1 then .ok .stake
    else if (b : Nat) = 2 then .ok (.setThreshold 3)
    else if (b : Nat) = 3 then .ok (.replaceKey 0 (50 : Nat))
    else .error (.builtin .invalidInstructionData)
  cpi _ c := if (c : Bool) then .ok () else .error (.builtin (.other 3))

/-- The signature of prepared key `k` over `(n, h)`. -/
def sg (k n h : Nat) : W.Sig := ((k, n, h) : Nat × Nat × Nat)

/-- The error of a result, if any. -/
def errOf {α : Type} : Except Err α → Option Err
  | .ok _ => none
  | .error e => some e

/-- The success of every step of `tr` from `s`, in order. -/
def oks (s : State W) : List (Instr W) → List Bool
  | [] => []
  | i :: rest => succeeds o s i :: oks (apply o s i) rest

/-- InitBunker: initializer `7`, 2-of-3. -/
def s0 : State W where
  initializer := (7 : Nat)
  threshold := 2
  keyCount := 3
  present := noBits
  finalized := false
  pending := false
  approvals := noBits
  pendingHash := (0 : Nat)
  nonce := 0
  proposalNonce := 0
  keys := fun _ => (0 : Nat)

theorem init_ok : init (T := W) (7 : Nat) 2 3 (0 : Nat) (0 : Nat) = .ok s0 := rfl

/-- add ×3 (raw keys 11, 12, 13 → prepared 111, 112, 113) → finalize. -/
def setup : List (Instr W) :=
  [.addKey (7 : Nat) true 0 (11 : Nat), .addKey (7 : Nat) true 1 (12 : Nat),
   .addKey (7 : Nat) true 2 (13 : Nat), .finalize (7 : Nat) true]

/-- The finalized bunker. -/
def sF : State W := runs o s0 setup

/-- Slot 0 proposes the stake action (hash 1), slot 1 approves, anyone executes. -/
def happy : List (Instr W) :=
  setup ++ [.propose (1 : Nat) 0 (sg 111 0 1), .approve 1 (sg 112 0 1), .execute (1 : Nat) true]

theorem happy_all_succeed : oks s0 happy = [true, true, true, true, true, true, true] := by decide +kernel

theorem happy_end : (runs o s0 happy).nonce = 1 ∧ (runs o s0 happy).pending = false ∧
    (runs o s0 happy).finalized = true ∧ execCount o s0 happy = 1 := by decide +kernel

theorem happy_reachable : Reachable o (runs o s0 happy) :=
  ⟨(7 : Nat), 2, 3, (0 : Nat), (0 : Nat), s0, happy, init_ok, rfl⟩

/-- One-shot SetThreshold 3 (hash 2) with slots 0 and 2. In between: slot 0 proposes hash 2,
    slot 1 replaces it with its own hash 9, a keyless party re-lands slot 0's Propose (revives
    hash 2), slot 1 replaces it again, and slot 1's re-landed approval fails `AlreadyApproved`.
    The one-shot still executes (I8), and is the only execution (nonce 1). -/
def oneshot : List (Instr W) :=
  setup ++ [.propose (2 : Nat) 0 (sg 111 0 2), .propose (9 : Nat) 1 (sg 112 0 9),
            .propose (2 : Nat) 0 (sg 111 0 2), .propose (9 : Nat) 1 (sg 112 0 9),
            .approve 1 (sg 112 0 9),
            .executeWithSigs [(0, sg 111 0 2), (2, sg 113 0 2)] (2 : Nat) true]

theorem oneshot_steps :
    oks s0 oneshot = [true, true, true, true, true, true, true, true, false, true] := by decide +kernel

theorem oneshot_end : (runs o s0 oneshot).threshold = 3 ∧ (runs o s0 oneshot).nonce = 1 ∧
    execCount o s0 oneshot = 1 := by decide +kernel

/-! The attacker, on the finalized bunker `sF`. -/

theorem sF_finalized : sF.finalized = true := by decide +kernel

/-- A Propose with a signature not by slot 0's key fails `BadSignature`. -/
theorem attacker_propose_forged :
    errOf (step o sF (.propose (1 : Nat) 0 (sg 999 0 1))) = some (.bunker .badSignature) := by
  decide +kernel

/-- Setup is frozen: the initializer gets `AlreadyFinalized`, anyone else `IncorrectAuthority`,
    an unsigned call `MissingRequiredSignature`. -/
theorem attacker_setup_frozen :
    errOf (step o sF (.addKey (7 : Nat) true 0 (55 : Nat))) = some (.bunker .alreadyFinalized) ∧
    errOf (step o sF (.addKey (8 : Nat) true 0 (55 : Nat))) =
      some (.builtin .incorrectAuthority) ∧
    errOf (step o sF (.finalize (7 : Nat) false)) =
      some (.builtin .missingRequiredSignature) := by
  decide +kernel

/-- Execute with nothing pending fails `NoPending`; with one approval at threshold 2,
    `InsufficientApprovals`. -/
theorem attacker_execute_without_quorum :
    errOf (step o sF (.execute (1 : Nat) true)) = some (.bunker .noPending) ∧
    errOf (step o (apply o sF (.propose (1 : Nat) 0 (sg 111 0 1))) (.execute (1 : Nat) true)) =
      some (.bunker .insufficientApprovals) := by
  decide +kernel

/-- A one-shot with garbage signatures fails `BadSignature`; one entry twice,
    `AlreadyApproved`; too few, `InsufficientApprovals`. -/
theorem attacker_oneshot :
    errOf (step o sF (.executeWithSigs [(0, sg 0 0 0), (1, sg 0 0 0)] (1 : Nat) true)) =
      some (.bunker .badSignature) ∧
    errOf (step o sF (.executeWithSigs [(0, sg 111 0 1), (0, sg 111 0 1)] (1 : Nat) true)) =
      some (.bunker .alreadyApproved) ∧
    errOf (step o sF (.executeWithSigs [(0, sg 111 0 1)] (1 : Nat) true)) =
      some (.bunker .insufficientApprovals) := by
  decide +kernel

/-- Replay after the happy run's execution (nonce 1): the same Propose, Approve and one-shot
    signatures made at nonce 0 all fail `BadSignature` (I6). -/
theorem replay_rejected :
    errOf (step o (runs o s0 happy) (.propose (1 : Nat) 0 (sg 111 0 1))) =
      some (.bunker .badSignature) ∧
    errOf (step o (apply o (runs o s0 happy) (.propose (1 : Nat) 0 (sg 111 1 1)))
      (.approve 1 (sg 112 0 1))) = some (.bunker .badSignature) ∧
    errOf (step o (runs o s0 happy) (.executeWithSigs [(0, sg 111 0 1), (1, sg 112 0 1)]
      (1 : Nat) true)) = some (.bunker .badSignature) := by
  decide +kernel

/-- A failing stake CPI fails the whole Execute: the proposal stays pending, nonce 0 (I9). -/
theorem cpi_failure_reverts :
    errOf (step o (runs o s0 (setup ++ [.propose (1 : Nat) 0 (sg 111 0 1),
      .approve 1 (sg 112 0 1)])) (.execute (1 : Nat) false)) = some (.builtin (.other 3)) := by
  decide +kernel

/-- A replaced proposal is revived by re-landing its signatures at the same nonce (I7). -/
theorem revive :
    oks s0 (setup ++ [.propose (1 : Nat) 0 (sg 111 0 1), .propose (9 : Nat) 2 (sg 113 0 9),
      .propose (1 : Nat) 0 (sg 111 0 1), .approve 1 (sg 112 0 1), .execute (1 : Nat) true]) =
      [true, true, true, true, true, true, true, true, true] := by
  decide +kernel

/-- I6's hypothesis on a signature ("accepted only at nonce `N`") is satisfiable: slot 0's
    signature over hash 1 made at nonce 0 is accepted at nonce 0 only. -/
theorem nonvacuous_I6_hypothesis (n : Nat)
    (h : o.valid (111 : Nat) n (1 : Nat) (sg 111 0 1) = .ok true) : n = 0 := by
  simp [o, sg] at h
  omega

/-- A failing verifier CPI fails the instruction with the CPI's error (not `BadSignature`), on
    Propose, Approve and ExecuteWithSigs; a failing prepare CPI fails AddKey with its error. -/
theorem verifier_cpi_failure :
    errOf (step o sF (.propose (1 : Nat) 0 (7, 7, 7))) =
      some (.builtin .invalidAccountData) ∧
    errOf (step o (apply o sF (.propose (1 : Nat) 0 (sg 111 0 1))) (.approve 1 (7, 7, 7))) =
      some (.builtin .invalidAccountData) ∧
    errOf (step o sF (.executeWithSigs [(0, sg 111 0 1), (1, (7, 7, 7))] (1 : Nat) true)) =
      some (.builtin .invalidAccountData) ∧
    errOf (step o s0 (.addKey (7 : Nat) true 0 (7 : Nat))) = some (.builtin (.other 9)) := by
  decide +kernel

end LeanBunker.Model.Witness
