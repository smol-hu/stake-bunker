/-
  LeanBunker.Model.Trace — statements over sequences of transactions (`runs`, each instruction
  atomic): the nonce counts the successful executions (I5 over traces), no signature crosses an
  execution (I6), nothing but an execution can stop a valid one-shot (I8), and the step
  invariants hold on every reachable bunker.
-/
import LeanBunker.Model.Theorems

namespace LeanBunker.Model

variable {T : Sorts}

/-! ## Helpers -/

/-- One transaction moves the nonce by one exactly when it is an execution that succeeds. -/
theorem apply_nonce (o : Oracle T) (s : State T) (i : Instr T) :
    (apply o s i).nonce = s.nonce + (if i.isExecution && succeeds o s i then 1 else 0) := by
  unfold apply succeeds
  split
  · rename_i s' hs
    rw [I5_nonce_only_on_execution o s s' i hs]
    cases i.isExecution <;> simp
  · simp

/-- A property kept by every successful step is kept by every transaction. -/
theorem apply_preserves (P : State T → Prop) (o : Oracle T)
    (hP : ∀ s s' i, P s → step o s i = .ok s' → P s') (s : State T) (i : Instr T) (hs : P s) :
    P (apply o s i) := by
  unfold apply
  split
  · rename_i s' h; exact hP s s' i hs h
  · exact hs

/-- ... and by every sequence of transactions. -/
theorem runs_preserves (P : State T → Prop) (o : Oracle T)
    (hP : ∀ s s' i, P s → step o s i = .ok s' → P s') :
    ∀ (tr : List (Instr T)) (s : State T), P s → P (runs o s tr)
  | [], _, hs => hs
  | i :: rest, s, hs => runs_preserves P o hP rest (apply o s i) (apply_preserves P o hP s i hs)

/-- The fields Propose and Approve never write, and AddKey/Finalize cannot write after
    Finalize: a finalized bunker `t` with the same such fields as `s`. -/
def SameCore (s t : State T) : Prop :=
  t.initializer = s.initializer ∧ t.threshold = s.threshold ∧ t.keyCount = s.keyCount ∧
  t.present = s.present ∧ t.finalized = s.finalized ∧ t.nonce = s.nonce ∧ t.keys = s.keys

/-- `s` with the four fields Propose and Approve may write replaced. -/
abbrev voteFrame (s : State T) (p : Bool) (a : Slot → Bool) (ph : T.Hash) (pn : Nat) :
    State T :=
  { s with pending := p, approvals := a, pendingHash := ph, proposalNonce := pn }

theorem sameCore_eq {s t : State T} (h : SameCore s t) :
    t = voteFrame s t.pending t.approvals t.pendingHash t.proposalNonce := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases s; cases t
  simp_all

/-- On a finalized bunker, a non-execution transaction keeps the core. -/
theorem sameCore_apply (o : Oracle T) (s : State T) (hf : s.finalized = true) (x : Instr T)
    (hx : x.isExecution = false) : SameCore s (apply o s x) := by
  unfold apply
  split
  · rename_i s' h
    obtain ⟨h1, h2, h3, h4, h5⟩ := I16_only_executions_change_keys o s s' x hf h
    have hn := I5_nonce_only_on_execution o s s' x h
    rw [hx] at hn
    obtain ⟨h6, h7⟩ := h5 hx
    exact ⟨h2, h7, h3, h4, h1.trans hf.symm, hn, h6⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sameCore_trans {s t u : State T} (h1 : SameCore s t) (h2 : SameCore t u) :
    SameCore s u := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    b7.trans a7⟩

/-- On a finalized bunker, any sequence of non-execution transactions keeps the core. -/
theorem sameCore_runs (o : Oracle T) :
    ∀ (tr : List (Instr T)) (s : State T), s.finalized = true →
      (∀ x ∈ tr, x.isExecution = false) → SameCore s (runs o s tr)
  | [], _, _, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | x :: rest, s, hf, htr => by
    have h1 := sameCore_apply o s hf x (htr x (List.mem_cons_self ..))
    have h2 := sameCore_runs o rest (apply o s x) (h1.2.2.2.2.1.trans hf)
      (fun y hy => htr y (List.mem_cons_of_mem _ hy))
    exact sameCore_trans h1 h2

theorem verifyEntries_frame (o : Oracle T) (s : State T) (p : Bool) (a : Slot → Bool)
    (ph : T.Hash) (pn : Nat) (hash : T.Hash) :
    ∀ (es : List (Nat × T.Sig)) (seen : Slot → Bool),
      verifyEntries o (voteFrame s p a ph pn) hash es seen = verifyEntries o s hash es seen
  | [], _ => rfl
  | (idx, σ) :: rest, seen => by
    simp only [verifyEntries]
    have hc : checkKeyIndex (voteFrame s p a ph pn) idx = checkKeyIndex s idx := rfl
    rw [hc]
    split
    · rfl
    · simp only [verifyEntries_frame o s p a ph pn hash rest]

theorem keyAction_frame (o : Oracle T) (s : State T) (p : Bool) (a : Slot → Bool)
    (ph : T.Hash) (pn : Nat) (act : Act T.Raw) :
    keyAction o (voteFrame s p a ph pn) act =
      match keyAction o s act with
      | .ok r => .ok (voteFrame r p a ph pn)
      | .error e => .error e := by
  cases act with
  | replaceKey idx raw =>
    have hi : installKey o (voteFrame s p a ph pn) = installKey o s := rfl
    by_cases hc : idx < s.keyCount ∧ idx < 3
    · simp only [keyAction, hi, hc, and_self, ↓reduceDIte]
      cases installKey o s ⟨idx, hc.2⟩ raw <;> rfl
    · simp only [keyAction, hc, ↓reduceDIte]
  | setThreshold t =>
    by_cases ht : t = 0 ∨ s.keyCount < t
    · simp only [keyAction, ht, ↓reduceIte]
    · simp only [keyAction, ht, ↓reduceIte]
  | stake => rfl

theorem runAction_frame (o : Oracle T) (s s' : State T) (p : Bool) (a : Slot → Bool)
    (ph : T.Hash) (pn : Nat) (b : T.Bytes) (c : T.Ctx) (h : runAction o s b c = .ok s') :
    runAction o (voteFrame s p a ph pn) b c =
      .ok { s' with pendingHash := ph, proposalNonce := pn } := by
  unfold runAction at h ⊢
  cases hp : o.parse b c with
  | error e => simp [hp] at h
  | ok act =>
    simp only [hp] at h ⊢
    rw [keyAction_frame]
    cases hk : keyAction o s act with
    | error e => simp [hk] at h
    | ok r =>
      simp only [hk] at h ⊢
      cases act with
      | stake =>
        cases hc : o.cpi b c with
        | error e => simp [hc] at h
        | ok u =>
          simp only [hc] at h ⊢
          cases h
          rfl
      | replaceKey idx raw => cases h; rfl
      | setThreshold t => cases h; rfl

theorem executeWithSigs_frame (o : Oracle T) (s s' : State T) (p : Bool) (a : Slot → Bool)
    (ph : T.Hash) (pn : Nat) (es : List (Nat × T.Sig)) (b : T.Bytes) (c : T.Ctx)
    (h : step o s (.executeWithSigs es b c) = .ok s') :
    step o (voteFrame s p a ph pn) (.executeWithSigs es b c) =
      .ok { s' with pendingHash := ph, proposalNonce := pn } := by
  obtain ⟨hf, hc, ht, hn, hv, hr⟩ := step_executeWithSigs_ok h
  have hv' := (verifyEntries_frame o s p a ph pn (o.sha b) es noBits).trans hv
  have hr' := runAction_frame o s s' p a ph pn b c hr
  simp only [step, hv', hr']
  simp [hf, Nat.not_lt.2 hc, Nat.not_lt.2 ht, Nat.not_le.2 hn]

/-- **Trace I5.** After any sequence of transactions, the nonce has grown by exactly the number
    of executions that succeeded. -/
theorem trace_nonce_eq_executions (o : Oracle T) (s : State T) (tr : List (Instr T)) :
    (runs o s tr).nonce = s.nonce + execCount o s tr := by
  induction tr generalizing s with
  | nil => rfl
  | cons x rest ih =>
    simp only [runs, execCount]
    rw [ih, apply_nonce]
    omega

/-- **Trace I5.** The nonce never decreases. -/
theorem trace_nonce_monotone (o : Oracle T) (s : State T) (tr : List (Instr T)) :
    s.nonce ≤ (runs o s tr).nonce := by
  rw [trace_nonce_eq_executions]
  omega

/-- **I6.** Let an execution succeed at nonce `N`, then any transactions run. Take a signature
    `σ` that `valid` accepts for key `k` and hash `hash` only at nonce `N` (a signature "made at
    `N`"). Then no Propose, Approve or ExecuteWithSigs can use it any more: a Propose of `hash`
    or an Approve of pending `hash` naming a slot that holds `k`, or an ExecuteWithSigs for an
    action hashing to `hash` with an entry `(slot holding k, σ)`, fails. Together with I8
    (an execution clears every approval bit) a signature never contributes to two
    executions. The hypothesis `honly` (named `Proofs.Assumptions.SigOnlyAt`) is a cryptographic
    assumption, not something the program checks: it is recorded, with its justification, as
    `Proofs.Assumptions.falcon_signature_bound_to_nonce` (the signed message includes the nonce;
    accepting the signature at another nonce would be a Falcon forgery). -/
theorem I6_no_signature_across_executions (o : Oracle T) (s s1 : State T) (x : Instr T)
    (hx : x.isExecution = true) (hex : step o s x = .ok s1) (tr : List (Instr T))
    (k : T.Key) (hash : T.Hash) (σ : T.Sig)
    (honly : ∀ n, o.valid k n hash σ = .ok true → n = s.nonce) :
    (∀ idx (hi : idx < 3), (runs o s1 tr).keys ⟨idx, hi⟩ = k →
      succeeds o (runs o s1 tr) (.propose hash idx σ) = false) ∧
    (∀ idx (hi : idx < 3), (runs o s1 tr).keys ⟨idx, hi⟩ = k →
      (runs o s1 tr).pendingHash = hash →
      succeeds o (runs o s1 tr) (.approve idx σ) = false) ∧
    (∀ entries action ctx idx (hi : idx < 3), (idx, σ) ∈ entries →
      (runs o s1 tr).keys ⟨idx, hi⟩ = k → o.sha action = hash →
      succeeds o (runs o s1 tr) (.executeWithSigs entries action ctx) = false) := by
  have hn1 := I5_nonce_only_on_execution o s s1 x hex
  rw [hx] at hn1
  have hmono := trace_nonce_monotone o s1 tr
  simp only [↓reduceIte] at hn1
  have hne : (runs o s1 tr).nonce ≠ s.nonce := by omega
  refine ⟨fun idx hi hk => ?_, fun idx hi hk hph => ?_, fun es action ctx idx hi hmem hk hsha => ?_⟩
  · unfold succeeds
    split
    · rename_i s' hs
      obtain ⟨-, hi', -, -, hv, -⟩ := step_propose_ok hs
      exact absurd (honly _ (hk ▸ hv)) hne
    · rfl
  · unfold succeeds
    split
    · rename_i s' hs
      obtain ⟨-, -, hi', -, -, -, hv, -⟩ := step_approve_ok hs
      rw [hph] at hv
      exact absurd (honly _ (hk ▸ hv)) hne
    · rfl
  · unfold succeeds
    split
    · rename_i s' hs
      obtain ⟨-, -, -, -, hall⟩ :=
        I2_oneshot_needs_threshold_valid_distinct o _ s' es action ctx hs
      obtain ⟨hi', -, -, hv⟩ := hall (idx, σ) hmem
      rw [hsha] at hv
      exact absurd (honly _ (hk ▸ hv)) hne
    · rfl

/-- **I8 (liveness of the one-shot).** If an ExecuteWithSigs succeeds on `s`, it still succeeds
    after ANY sequence of non-execution transactions (Propose and Approve by any party with any
    signatures, re-landed or not, and AddKey/Finalize attempts), with the same result except for
    the two fields those transactions may have changed and the execution does not write
    (`pending_hash`, `proposal_nonce`). The external context `ctx` (the stake accounts and
    chain state the action's CPI sees, `Oracle.cpi`'s input) is held FIXED: the statement says
    nothing about an interleaving that also changes the stake chain state, under which the
    stake CPI itself may fail. -/
theorem I8_oneshot_survives_interleaving (o : Oracle T) (s s' : State T)
    (entries : List (Nat × T.Sig)) (action : T.Bytes) (ctx : T.Ctx)
    (h : step o s (.executeWithSigs entries action ctx) = .ok s')
    (tr : List (Instr T)) (htr : ∀ x ∈ tr, x.isExecution = false) :
    step o (runs o s tr) (.executeWithSigs entries action ctx) =
      .ok { s' with pendingHash := (runs o s tr).pendingHash,
                    proposalNonce := (runs o s tr).proposalNonce } := by
  have hf := (step_executeWithSigs_ok h).1
  have e := sameCore_eq (sameCore_runs o tr s hf htr)
  have := executeWithSigs_frame o s s' (runs o s tr).pending (runs o s tr).approvals
    (runs o s tr).pendingHash (runs o s tr).proposalNonce entries action ctx h
  rw [← e] at this
  exact this

/-- **Trace invariants.** Every reachable bunker satisfies I15's bounds, I3's distinct keys,
    I5's `proposal_nonce == nonce` while pending, and `nonce ≤ u64::MAX`. -/
theorem trace_invariants (o : Oracle T) (s : State T) (hr : Reachable o s) :
    Bounds s ∧ KeysDistinct s ∧ ProposalNonceOk s ∧ s.nonce ≤ NONCE_MAX := by
  obtain ⟨a, t, n, zk, zh, s0, tr, hi, rfl⟩ := hr
  have h0 : Bounds s0 ∧ KeysDistinct s0 ∧ ProposalNonceOk s0 ∧ s0.nonce ≤ NONCE_MAX := by
    refine ⟨I15_init_bounds a t n zk zh s0 hi, I3_init_keys_distinct a t n zk zh s0 hi, ?_, ?_⟩
    · unfold init at hi; split at hi
      · cases hi; intro hp; cases hp
      · cases hi
    · unfold init at hi; split at hi
      · cases hi; simp [NONCE_MAX]
      · cases hi
  refine runs_preserves
    (fun s => Bounds s ∧ KeysDistinct s ∧ ProposalNonceOk s ∧ s.nonce ≤ NONCE_MAX) o
    (fun s s' i hs h => ⟨I15_threshold_bounds_preserved o s s' i hs.1 h,
      I3_present_keys_distinct o s s' i hs.2.1 h, (I5_proposal_nonce o s s' i hs.2.2.1 h).1,
      I5_nonce_bound o s s' i hs.2.2.2 h⟩) tr s0 h0

end LeanBunker.Model
