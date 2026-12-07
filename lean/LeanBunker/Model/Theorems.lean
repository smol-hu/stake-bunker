/-
  LeanBunker.Model.Theorems — SPEC §10 invariants I1–I3, I5, I7, I8 (completion), I15–I17 about
  one `step` of the model. Statements over traces (I6, I8's interleaving, the trace invariants)
  are in `Model.Trace`.

  Every theorem quantifies over every `Oracle` (signature verification, key preparation, sha256,
  decoding, stake CPI) and assumes nothing about it, except where it is explicitly about the
  signatures an instruction accepted.
-/
import LeanBunker.Model.Step

namespace LeanBunker.Model

variable {T : Sorts}

/-- I3's key invariant: no two present slots hold the same key. -/
def KeysDistinct (s : State T) : Prop :=
  ∀ i j : Slot, i ≠ j → s.present i = true → s.present j = true → s.keys i ≠ s.keys j

/-- I15's bounds: `1 ≤ threshold ≤ key_count ≤ 3`. -/
def Bounds (s : State T) : Prop :=
  1 ≤ s.threshold ∧ s.threshold ≤ s.keyCount ∧ s.keyCount ≤ 3

/-- I5's proposal nonce: while a proposal is pending, `proposal_nonce == nonce`. -/
def ProposalNonceOk (s : State T) : Prop :=
  s.pending = true → s.proposalNonce = s.nonce

/-! ## Inversion lemmas: what a successful helper or instruction implies -/

theorem mem_allSlots (j : Slot) : j ∈ allSlots := by
  revert j; decide

theorem allSlots_nodup : allSlots.Nodup := by decide

theorem checkKeyIndex_ok {s : State T} {idx : Nat} {i : Slot}
    (h : checkKeyIndex s idx = .ok i) : i.val = idx ∧ idx < s.keyCount ∧ s.present i = true := by
  unfold checkKeyIndex at h
  split at h
  · split at h
    · cases h; simp_all
    · cases h
  · cases h

theorem checkSetup_ok {s : State T} {c : T.Addr} {sg : Bool} (h : checkSetup s c sg = .ok ()) :
    sg = true ∧ c = s.initializer ∧ s.finalized = false := by
  unfold checkSetup at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · simp_all

theorem installKey_ok {o : Oracle T} {s : State T} {i : Slot} {raw : T.Raw} {k : T.Key}
    (h : installKey o s i raw = .ok k) :
    o.prepare raw = .ok (some k) ∧ ∀ j, j ≠ i → s.present j = true → s.keys j ≠ k := by
  unfold installKey at h
  split at h
  · cases h
  · cases h
  · rename_i k' hk
    split at h
    · cases h
    · rename_i hany
      cases h
      refine ⟨hk, fun j hj hp hkj => hany ?_⟩
      rw [List.any_eq_true]
      exact ⟨j, mem_allSlots j, by simp [hj, hp, hkj]⟩

/-- What a successful key action may do to the keys and the threshold: keep the keys, or store
    in a slot below `key_count` a key no other present slot holds; keep the threshold, or set
    one in `1..key_count`. -/
def KeyChange (s : State T) (ks : Slot → T.Key) (t : Nat) : Prop :=
  (ks = s.keys ∨ ∃ i k, i.val < s.keyCount ∧
      (∀ j, j ≠ i → s.present j = true → s.keys j ≠ k) ∧ ks = setKey s.keys i k) ∧
  (t = s.threshold ∨ (1 ≤ t ∧ t ≤ s.keyCount))

theorem keyAction_ok {o : Oracle T} {s s1 : State T} {a : Act T.Raw}
    (h : keyAction o s a = .ok s1) :
    ∃ ks t, KeyChange s ks t ∧ s1 = { s with keys := ks, threshold := t } := by
  cases a with
  | replaceKey idx raw =>
    simp only [keyAction] at h
    split at h
    · rename_i hi
      split at h
      · rename_i k hk
        cases h
        obtain ⟨_, hd⟩ := installKey_ok hk
        exact ⟨_, s.threshold, ⟨.inr ⟨_, k, hi.1, hd, rfl⟩, .inl rfl⟩, rfl⟩
      · cases h
    · cases h
  | setThreshold t =>
    simp only [keyAction] at h
    split at h
    · cases h
    · rename_i ht
      cases h
      exact ⟨s.keys, t, ⟨.inl rfl, .inr (by omega)⟩, rfl⟩
  | stake =>
    simp only [keyAction] at h
    cases h
    exact ⟨s.keys, s.threshold, ⟨.inl rfl, .inl rfl⟩, rfl⟩

theorem runAction_ok {o : Oracle T} {s s' : State T} {b : T.Bytes} {c : T.Ctx}
    (h : runAction o s b c = .ok s') :
    ∃ ks t, KeyChange s ks t ∧
      s' = { s with keys := ks, threshold := t, nonce := s.nonce + 1, pending := false,
                    approvals := noBits } := by
  unfold runAction at h
  split at h
  · cases h
  · rename_i a _
    split at h
    · cases h
    · rename_i s1 hs1
      obtain ⟨ks, t, hkc, rfl⟩ := keyAction_ok hs1
      refine ⟨ks, t, hkc, ?_⟩
      split at h
      · split at h
        · cases h
        · cases h; rfl
      · cases h; rfl

theorem verifyEntries_ok {o : Oracle T} {s : State T} {hash : T.Hash} :
    ∀ {es : List (Nat × T.Sig)} {seen : Slot → Bool}, verifyEntries o s hash es seen = .ok () →
    (es.map Prod.fst).Nodup ∧ ∀ e ∈ es, ∃ hi : e.1 < 3, e.1 < s.keyCount ∧
      s.present ⟨e.1, hi⟩ = true ∧ seen ⟨e.1, hi⟩ = false ∧
      o.valid (s.keys ⟨e.1, hi⟩) s.nonce hash e.2 = .ok true
  | [], _, _ => by simp
  | (idx, σ) :: rest, seen, h => by
    simp only [verifyEntries] at h
    split at h
    · cases h
    · rename_i i hi
      obtain ⟨rfl, hk, hp⟩ := checkKeyIndex_ok hi
      split at h
      · cases h
      · rename_i hseen
        split at h
        · cases h
        · cases h
        · rename_i hval
          obtain ⟨hnd, hall⟩ := verifyEntries_ok h
          refine ⟨?_, ?_⟩
          · refine List.nodup_cons.2 ⟨fun hm => ?_, hnd⟩
            obtain ⟨e, he, heq⟩ := List.mem_map.1 hm
            obtain ⟨hi', _, _, hs, _⟩ := hall e he
            have : (⟨e.1, hi'⟩ : Slot) = i := Fin.ext heq
            simp [setBit, this] at hs
          · intro e he
            rcases List.mem_cons.1 he with rfl | he
            · exact ⟨i.isLt, hk, hp, by simpa using hseen, hval⟩
            · obtain ⟨hi', hk', hp', hs, hv⟩ := hall e he
              refine ⟨hi', hk', hp', ?_, hv⟩
              simp only [setBit] at hs
              split at hs
              · cases hs
              · exact hs

theorem step_addKey_ok {o : Oracle T} {s s' : State T} {c : T.Addr} {sg : Bool} {idx : Nat}
    {raw : T.Raw} (h : step o s (.addKey c sg idx raw) = .ok s') :
    sg = true ∧ c = s.initializer ∧ s.finalized = false ∧
    ∃ (hi : idx < 3) (k : T.Key), idx < s.keyCount ∧ s.present ⟨idx, hi⟩ = false ∧
      (∀ j, j ≠ ⟨idx, hi⟩ → s.present j = true → s.keys j ≠ k) ∧
      s' = { s with keys := setKey s.keys ⟨idx, hi⟩ k, present := setBit s.present ⟨idx, hi⟩ } := by
  simp only [step] at h
  split at h
  · cases h
  · rename_i hc
    obtain ⟨h1, h2, h3⟩ := checkSetup_ok hc
    refine ⟨h1, h2, h3, ?_⟩
    split at h
    · rename_i hi
      split at h
      · cases h
      · rename_i hp
        split at h
        · cases h
        · rename_i k hk
          cases h
          exact ⟨hi.2, k, hi.1, by simpa using hp, (installKey_ok hk).2, rfl⟩
    · cases h

theorem step_finalize_ok {o : Oracle T} {s s' : State T} {c : T.Addr} {sg : Bool}
    (h : step o s (.finalize c sg) = .ok s') :
    sg = true ∧ c = s.initializer ∧ s.finalized = false ∧ boundsOk s.threshold s.keyCount = true ∧
    (∀ j : Slot, j.val < s.keyCount → s.present j = true) ∧ s' = { s with finalized := true } := by
  simp only [step] at h
  split at h
  · cases h
  · rename_i hc
    obtain ⟨h1, h2, h3⟩ := checkSetup_ok hc
    refine ⟨h1, h2, h3, ?_⟩
    split at h
    · cases h
    · rename_i hb
      split at h
      · cases h
      · rename_i hall
        cases h
        refine ⟨by simpa using hb, fun j hj => ?_, rfl⟩
        simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hall
        have := hall j (mem_allSlots j)
        simpa [hj] using this

theorem step_propose_ok {o : Oracle T} {s s' : State T} {hash : T.Hash} {idx : Nat} {σ : T.Sig}
    (h : step o s (.propose hash idx σ) = .ok s') :
    s.finalized = true ∧ ∃ hi : idx < 3, idx < s.keyCount ∧ s.present ⟨idx, hi⟩ = true ∧
      o.valid (s.keys ⟨idx, hi⟩) s.nonce hash σ = .ok true ∧
      ((s.pending = true ∧ s.pendingHash = hash ∧ s.approvals ⟨idx, hi⟩ = false ∧
          s' = { s with approvals := setBit s.approvals ⟨idx, hi⟩, proposalNonce := s.nonce }) ∨
       (¬ (s.pending = true ∧ s.pendingHash = hash) ∧
          s' = { s with pending := true, pendingHash := hash, approvals := onlyBit ⟨idx, hi⟩,
                        proposalNonce := s.nonce })) := by
  simp only [step] at h
  split at h
  · cases h
  · rename_i hf
    refine ⟨by simpa using hf, ?_⟩
    split at h
    · cases h
    · rename_i i hi
      obtain ⟨rfl, hk, hp⟩ := checkKeyIndex_ok hi
      refine ⟨i.isLt, hk, hp, ?_⟩
      split at h
      · cases h
      · rename_i hsame
        split at h
        · cases h
        · cases h
        · rename_i hval
          refine ⟨hval, ?_⟩
          split at h
          · rename_i hs
            cases h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
            refine .inl ⟨hs.1, hs.2, ?_, rfl⟩
            simpa [hs.1, hs.2] using hsame
          · rename_i hs
            cases h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
            exact .inr ⟨hs, rfl⟩

theorem step_approve_ok {o : Oracle T} {s s' : State T} {idx : Nat} {σ : T.Sig}
    (h : step o s (.approve idx σ) = .ok s') :
    s.finalized = true ∧ s.pending = true ∧ ∃ hi : idx < 3, idx < s.keyCount ∧
      s.present ⟨idx, hi⟩ = true ∧ s.approvals ⟨idx, hi⟩ = false ∧
      o.valid (s.keys ⟨idx, hi⟩) s.nonce s.pendingHash σ = .ok true ∧
      s' = { s with approvals := setBit s.approvals ⟨idx, hi⟩ } := by
  simp only [step] at h
  split at h
  · cases h
  · rename_i hf
    split at h
    · cases h
    · rename_i hpe
      refine ⟨by simpa using hf, by simpa using hpe, ?_⟩
      split at h
      · cases h
      · rename_i i hi
        obtain ⟨rfl, hk, hp⟩ := checkKeyIndex_ok hi
        refine ⟨i.isLt, hk, hp, ?_⟩
        split at h
        · cases h
        · rename_i ha
          split at h
          · cases h
          · cases h
          · rename_i hval
            cases h
            exact ⟨by simpa using ha, hval, rfl⟩

theorem step_execute_ok {o : Oracle T} {s s' : State T} {b : T.Bytes} {c : T.Ctx}
    (h : step o s (.execute b c) = .ok s') :
    s.finalized = true ∧ s.pending = true ∧ s.threshold ≤ approvedCount s ∧
    o.sha b = s.pendingHash ∧ s.nonce < NONCE_MAX ∧ runAction o s b c = .ok s' := by
  simp only [step] at h
  split at h
  · cases h
  · rename_i hf
    split at h
    · cases h
    · rename_i hp
      split at h
      · cases h
      · rename_i hq
        split at h
        · cases h
        · rename_i hh
          split at h
          · cases h
          · rename_i hn
            exact ⟨by simpa using hf, by simpa using hp, by omega, by simpa using hh, by omega, h⟩

theorem step_executeWithSigs_ok {o : Oracle T} {s s' : State T} {es : List (Nat × T.Sig)}
    {b : T.Bytes} {c : T.Ctx} (h : step o s (.executeWithSigs es b c) = .ok s') :
    s.finalized = true ∧ es.length ≤ s.keyCount ∧ s.threshold ≤ es.length ∧
    s.nonce < NONCE_MAX ∧ verifyEntries o s (o.sha b) es noBits = .ok () ∧
    runAction o s b c = .ok s' := by
  simp only [step] at h
  split at h
  · cases h
  · rename_i hf
    split at h
    · cases h
    · rename_i hc
      split at h
      · cases h
      · rename_i ht
        split at h
        · cases h
        · rename_i hn
          split at h
          · cases h
          · rename_i hv
            exact ⟨by simpa using hf, by omega, by omega, by omega, hv, h⟩

/-- Storing a key that no other present slot holds keeps the present keys distinct, also when
    the slot becomes present. -/
theorem distinct_set {K : Type} (p : Slot → Bool) (ks : Slot → K) (i : Slot) (k : K)
    (hd : ∀ a b, a ≠ b → p a = true → p b = true → ks a ≠ ks b)
    (hk : ∀ j, j ≠ i → p j = true → ks j ≠ k) :
    ∀ a b, a ≠ b → setBit p i a = true → setBit p i b = true →
      setKey ks i k a ≠ setKey ks i k b := by
  intro a b hab pa pb
  simp only [setBit, setKey] at *
  by_cases ha : a = i <;> by_cases hb : b = i
  · exact absurd (ha.trans hb.symm) hab
  · simp only [ha, hb, ↓reduceIte] at pb ⊢
    exact fun e => hk b hb pb e.symm
  · simp only [ha, hb, ↓reduceIte] at pa ⊢
    exact hk a ha pa
  · simp only [ha, hb, ↓reduceIte] at pa pb ⊢
    exact hd a b hab pa pb

/-- A successful key action keeps the present keys distinct (present slots unchanged). -/
theorem distinct_keyChange {s : State T} {ks : Slot → T.Key} {t : Nat} (hd : KeysDistinct s)
    (hc : KeyChange s ks t) :
    ∀ a b, a ≠ b → s.present a = true → s.present b = true → ks a ≠ ks b := by
  rcases hc.1 with rfl | ⟨i, k, -, hk, rfl⟩
  · exact hd
  · intro a b hab pa pb
    have mono : ∀ j, s.present j = true → setBit s.present i j = true := by
      intro j hj; simp only [setBit]; split <;> simp_all
    exact distinct_set s.present s.keys i k hd hk a b hab (mono a pa) (mono b pb)

/-- What a successful `runAction` did, by the decoded action: a stake action keeps keys and
    threshold; ReplaceKey stores in its (in-range) slot a prepared key no other present slot
    holds and keeps the threshold; SetThreshold stores its `t ∈ 1..key_count` and keeps the
    keys. -/
def ActEffect (o : Oracle T) (s s' : State T) (a : Act T.Raw) : Prop :=
  (a = .stake → s'.keys = s.keys ∧ s'.threshold = s.threshold) ∧
  (∀ idx raw, a = .replaceKey idx raw → s'.threshold = s.threshold ∧
    ∃ (hi : idx < 3) (k : T.Key), idx < s.keyCount ∧ o.prepare raw = .ok (some k) ∧
      (∀ j, j ≠ ⟨idx, hi⟩ → s.present j = true → s.keys j ≠ k) ∧
      s'.keys = setKey s.keys ⟨idx, hi⟩ k) ∧
  (∀ t, a = .setThreshold t → s'.keys = s.keys ∧ s'.threshold = t ∧ 1 ≤ t ∧ t ≤ s.keyCount)

theorem runAction_spec {o : Oracle T} {s s' : State T} {b : T.Bytes} {c : T.Ctx}
    (h : runAction o s b c = .ok s') : ∃ a, o.parse b c = .ok a ∧ ActEffect o s s' a := by
  unfold runAction at h
  split at h
  · cases h
  · rename_i a ha
    refine ⟨a, ha, ?_⟩
    split at h
    · cases h
    · rename_i s1 hs1
      have hs' : s'.keys = s1.keys ∧ s'.threshold = s1.threshold := by
        split at h
        · split at h
          · cases h
          · cases h; exact ⟨rfl, rfl⟩
        · cases h; exact ⟨rfl, rfl⟩
      rw [ActEffect, hs'.1, hs'.2]
      cases a with
      | stake =>
        simp only [keyAction] at hs1
        cases hs1
        exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ he => (by cases he), fun _ he => (by cases he)⟩
      | setThreshold t =>
        simp only [keyAction] at hs1
        split at hs1
        · cases hs1
        · rename_i ht
          cases hs1
          refine ⟨fun he => (by cases he), fun _ _ he => (by cases he), fun t' he => ?_⟩
          cases he
          exact ⟨rfl, rfl, by omega, by omega⟩
      | replaceKey idx raw =>
        simp only [keyAction] at hs1
        split at hs1
        · rename_i hi
          split at hs1
          · rename_i k hk
            cases hs1
            obtain ⟨hp, hd⟩ := installKey_ok hk
            refine ⟨fun he => (by cases he), fun idx' raw' he => ?_, fun _ he => (by cases he)⟩
            cases he
            exact ⟨rfl, hi.2, k, hi.1, hp, hd, rfl⟩
          · cases hs1
        · cases hs1

/-! ## I1 -/

/-- **I1.** Execute succeeds only on a finalized bunker with a pending proposal whose hash is
    `sha256(action)`, and at least `threshold` DISTINCT slots, each present, below `key_count`
    and with its approval bit set. -/
theorem I1_execute_needs_quorum (o : Oracle T) (s s' : State T) (action : T.Bytes)
    (ctx : T.Ctx) (h : step o s (.execute action ctx) = .ok s') :
    s.finalized = true ∧ s.pending = true ∧ o.sha action = s.pendingHash ∧
    ∃ q : List Slot, q.Nodup ∧ s.threshold ≤ q.length ∧
      ∀ i ∈ q, s.approvals i = true ∧ s.present i = true ∧ i.val < s.keyCount := by
  obtain ⟨hf, hp, hq, hh, -, -⟩ := step_execute_ok h
  refine ⟨hf, hp, hh, _, allSlots_nodup.filter _, hq, fun i hi => ?_⟩
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hi
  exact ⟨hi.2.1.1, hi.2.1.2, hi.2.2⟩

/-! ## I2 -/

/-- **I2.** ExecuteWithSigs succeeds only on a finalized bunker, with at least `threshold` and
    at most `key_count` entries naming pairwise distinct slots, each present and below
    `key_count`, each with a signature that `valid` accepts for that slot's key over
    `(nonce, sha256(action))` at the CURRENT nonce. -/
theorem I2_oneshot_needs_threshold_valid_distinct (o : Oracle T) (s s' : State T)
    (entries : List (Nat × T.Sig)) (action : T.Bytes) (ctx : T.Ctx)
    (h : step o s (.executeWithSigs entries action ctx) = .ok s') :
    s.finalized = true ∧ s.threshold ≤ entries.length ∧ entries.length ≤ s.keyCount ∧
    (entries.map Prod.fst).Nodup ∧
    ∀ e ∈ entries, ∃ hi : e.1 < 3, e.1 < s.keyCount ∧ s.present ⟨e.1, hi⟩ = true ∧
      o.valid (s.keys ⟨e.1, hi⟩) s.nonce (o.sha action) e.2 = .ok true := by
  obtain ⟨hf, hc, ht, -, hv, -⟩ := step_executeWithSigs_ok h
  obtain ⟨hnd, hall⟩ := verifyEntries_ok hv
  refine ⟨hf, ht, hc, hnd, fun e he => ?_⟩
  obtain ⟨hi, hk, hp, -, hval⟩ := hall e he
  exact ⟨hi, hk, hp, hval⟩

/-! ## I3 -/

/-- **I3 (one slot counts once).** On a finalized bunker with a pending proposal, a slot whose
    approval bit is already set gets `AlreadyApproved` from a second Approve, and from a second
    Propose of the pending hash, whatever the signature; and an ExecuteWithSigs naming a slot
    twice never succeeds. -/
theorem I3_slot_counts_once (o : Oracle T) (s : State T) (i : Slot) (σ : T.Sig)
    (hf : s.finalized = true) (hp : s.pending = true) (hk : i.val < s.keyCount)
    (hpr : s.present i = true) (ha : s.approvals i = true) :
    step o s (.approve i.val σ) = .error (.bunker .alreadyApproved) ∧
    step o s (.propose s.pendingHash i.val σ) = .error (.bunker .alreadyApproved) ∧
    ∀ (entries : List (Nat × T.Sig)) (action : T.Bytes) (ctx : T.Ctx),
      ¬ (entries.map Prod.fst).Nodup →
      succeeds o s (.executeWithSigs entries action ctx) = false := by
  have hci : checkKeyIndex s i.val = .ok i := by
    simp [checkKeyIndex, hk, hpr]
  refine ⟨?_, ?_, ?_⟩
  · simp [step, hf, hp, hci, ha]
  · simp [step, hf, hp, hci, ha]
  · intro entries action ctx hnd
    unfold succeeds
    split
    · rename_i s' hs
      exact absurd (I2_oneshot_needs_threshold_valid_distinct o s s' entries action ctx hs).2.2.2.1 hnd
    · rfl

/-- **I3 (distinct keys), preservation.** Every successful instruction keeps the present keys
    pairwise distinct (AddKey and ReplaceKey reject a duplicate with `DuplicateKey`). -/
theorem I3_present_keys_distinct (o : Oracle T) (s s' : State T) (i : Instr T)
    (hd : KeysDistinct s) (h : step o s i = .ok s') : KeysDistinct s' := by
  cases i with
  | addKey c sg idx raw =>
    obtain ⟨-, -, -, hi, k, -, -, hk, rfl⟩ := step_addKey_ok h
    exact distinct_set s.present s.keys _ k hd hk
  | finalize c sg =>
    obtain ⟨-, -, -, -, -, rfl⟩ := step_finalize_ok h
    exact hd
  | propose hash idx σ =>
    obtain ⟨-, hi, -, -, -, ⟨-, -, -, rfl⟩ | ⟨-, rfl⟩⟩ := step_propose_ok h <;> exact hd
  | approve idx σ =>
    obtain ⟨-, -, hi, -, -, -, -, rfl⟩ := step_approve_ok h
    exact hd
  | execute b c =>
    obtain ⟨ks, t, hc, rfl⟩ := runAction_ok (step_execute_ok h).2.2.2.2.2
    intro a b
    exact distinct_keyChange hd hc a b
  | executeWithSigs es b c =>
    obtain ⟨ks, t, hc, rfl⟩ := runAction_ok (step_executeWithSigs_ok h).2.2.2.2.2
    intro a b
    exact distinct_keyChange hd hc a b

/-- **I3 (distinct keys), base.** A new bunker has no present key. -/
theorem I3_init_keys_distinct (a : T.Addr) (t n : Nat) (zk : T.Key) (zh : T.Hash) (s : State T)
    (h : init a t n zk zh = .ok s) : KeysDistinct s := by
  unfold init at h
  split at h
  · cases h
    intro i j _ hi
    simp [noBits] at hi
  · cases h

/-! ## I5 -/

/-- **I5 (nonce).** A successful Execute or ExecuteWithSigs moves the nonce by exactly +1; every
    other successful instruction leaves it unchanged. -/
theorem I5_nonce_only_on_execution (o : Oracle T) (s s' : State T) (i : Instr T)
    (h : step o s i = .ok s') :
    s'.nonce = if i.isExecution then s.nonce + 1 else s.nonce := by
  cases i with
  | addKey c sg idx raw =>
    obtain ⟨-, -, -, hi, k, -, -, -, rfl⟩ := step_addKey_ok h
    rfl
  | finalize c sg =>
    obtain ⟨-, -, -, -, -, rfl⟩ := step_finalize_ok h
    rfl
  | propose hash idx σ =>
    obtain ⟨-, hi, -, -, -, ⟨-, -, -, rfl⟩ | ⟨-, rfl⟩⟩ := step_propose_ok h <;> rfl
  | approve idx σ =>
    obtain ⟨-, -, hi, -, -, -, -, rfl⟩ := step_approve_ok h
    rfl
  | execute b c =>
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok (step_execute_ok h).2.2.2.2.2
    rfl
  | executeWithSigs es b c =>
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok (step_executeWithSigs_ok h).2.2.2.2.2
    rfl

/-- **I5 (atomicity).** A failed instruction changes nothing. True of the model by construction
    (`step` returns no state on failure), as of the chain by transaction atomicity. -/
theorem I5_failure_changes_nothing (o : Oracle T) (s : State T) (i : Instr T) (e : Err)
    (h : step o s i = .error e) : apply o s i = s := by
  simp [apply, h]

/-- **I5 (u64).** The nonce never passes `u64::MAX`: at `u64::MAX` executions fail with
    `ArithmeticOverflow`. -/
theorem I5_nonce_bound (o : Oracle T) (s s' : State T) (i : Instr T)
    (hb : s.nonce ≤ NONCE_MAX) (h : step o s i = .ok s') : s'.nonce ≤ NONCE_MAX := by
  have hn := I5_nonce_only_on_execution o s s' i h
  cases i with
  | execute b c =>
    have := (step_execute_ok h).2.2.2.2.1
    simp [Instr.isExecution] at hn
    omega
  | executeWithSigs es b c =>
    have := (step_executeWithSigs_ok h).2.2.2.1
    simp [Instr.isExecution] at hn
    omega
  | _ =>
    simp [Instr.isExecution] at hn
    omega

/-- **I5 (proposal nonce).** Only Propose writes `proposal_nonce`, and it writes the current
    nonce; so "while a proposal is pending, `proposal_nonce == nonce`" is preserved. -/
theorem I5_proposal_nonce (o : Oracle T) (s s' : State T) (i : Instr T)
    (hp : ProposalNonceOk s) (h : step o s i = .ok s') :
    ProposalNonceOk s' ∧
    (s'.proposalNonce = s.proposalNonce ∨ ∃ hash idx σ, i = .propose hash idx σ) := by
  unfold ProposalNonceOk at *
  cases i with
  | addKey c sg idx raw =>
    obtain ⟨-, -, -, hi, k, -, -, -, rfl⟩ := step_addKey_ok h
    exact ⟨hp, .inl rfl⟩
  | finalize c sg =>
    obtain ⟨-, -, -, -, -, rfl⟩ := step_finalize_ok h
    exact ⟨hp, .inl rfl⟩
  | propose hash idx σ =>
    obtain ⟨-, hi, -, -, -, ⟨-, -, -, rfl⟩ | ⟨-, rfl⟩⟩ := step_propose_ok h <;>
      exact ⟨fun _ => rfl, .inr ⟨hash, idx, σ, rfl⟩⟩
  | approve idx σ =>
    obtain ⟨-, -, hi, -, -, -, -, rfl⟩ := step_approve_ok h
    exact ⟨hp, .inl rfl⟩
  | execute b c =>
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok (step_execute_ok h).2.2.2.2.2
    exact ⟨fun hpf => (by simp at hpf), .inl rfl⟩
  | executeWithSigs es b c =>
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok (step_executeWithSigs_ok h).2.2.2.2.2
    exact ⟨fun hpf => (by simp at hpf), .inl rfl⟩

/-! ## I7 -/

/-- **I7.** A successful Propose of `hash` by slot `idx`: if `hash` is the pending hash, it adds
    exactly the proposer's bit (which was clear); otherwise it replaces the pending proposal and
    sets the approvals to exactly the proposer's bit, so earlier approvals never count toward
    the new hash. Either way `hash` is pending, `proposal_nonce = nonce`, and nothing else
    (nonce, keys, present slots, threshold, key count, phase) changes. -/
theorem I7_propose_join_or_replace (o : Oracle T) (s s' : State T) (hash : T.Hash) (idx : Nat)
    (σ : T.Sig) (h : step o s (.propose hash idx σ) = .ok s') :
    ∃ hi : idx < 3,
      s'.pending = true ∧ s'.pendingHash = hash ∧ s'.proposalNonce = s.nonce ∧
      (s.pending = true ∧ s.pendingHash = hash →
        s.approvals ⟨idx, hi⟩ = false ∧
        ∀ j, s'.approvals j = (decide (j = ⟨idx, hi⟩) || s.approvals j)) ∧
      (¬ (s.pending = true ∧ s.pendingHash = hash) →
        ∀ j, s'.approvals j = decide (j = ⟨idx, hi⟩)) ∧
      s'.nonce = s.nonce ∧ s'.keys = s.keys ∧ s'.present = s.present ∧
      s'.threshold = s.threshold ∧ s'.keyCount = s.keyCount ∧ s'.finalized = s.finalized := by
  obtain ⟨-, hi, -, -, -, ⟨hp, hh, ha, rfl⟩ | ⟨hn, rfl⟩⟩ := step_propose_ok h
  · refine ⟨hi, hp, hh, rfl, fun _ => ⟨ha, fun j => ?_⟩, fun hn => absurd ⟨hp, hh⟩ hn,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [setBit]
    split <;> simp_all
  · exact ⟨hi, rfl, rfl, rfl, fun hs => absurd hs hn, fun _ j => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## I8 (completion) -/

/-- **I8 (completion).** After a successful Execute or ExecuteWithSigs nothing is pending and no
    approval bit is set, so the proposal pending before it can no longer be approved or executed
    (`NoPending`) until a new Propose. -/
theorem I8_execution_completes (o : Oracle T) (s s' : State T) (x : Instr T)
    (hx : x.isExecution = true) (h : step o s x = .ok s') :
    s'.pending = false ∧ (∀ j, s'.approvals j = false) ∧
    (∀ idx σ, step o s' (.approve idx σ) = .error (.bunker .noPending)) ∧
    (∀ action ctx, step o s' (.execute action ctx) = .error (.bunker .noPending)) := by
  have hfin : s.finalized = true ∧ ∃ b c, runAction o s b c = .ok s' := by
    cases x with
    | execute b c =>
      obtain ⟨hf, -, -, -, -, hr⟩ := step_execute_ok h
      exact ⟨hf, b, c, hr⟩
    | executeWithSigs es b c =>
      obtain ⟨hf, -, -, -, -, hr⟩ := step_executeWithSigs_ok h
      exact ⟨hf, b, c, hr⟩
    | _ => simp [Instr.isExecution] at hx
  obtain ⟨hf, b, c, hr⟩ := hfin
  obtain ⟨ks, t, -, rfl⟩ := runAction_ok hr
  refine ⟨rfl, fun _ => rfl, fun idx σ => ?_, fun action ctx => ?_⟩ <;> simp [step, hf]

/-! ## I15 -/

/-- **I15 (InitBunker).** A created bunker satisfies the bounds. -/
theorem I15_init_bounds (a : T.Addr) (t n : Nat) (zk : T.Key) (zh : T.Hash) (s : State T)
    (h : init a t n zk zh = .ok s) : Bounds s := by
  unfold init at h
  split at h
  · rename_i hb
    cases h
    simp only [boundsOk, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hb
    dsimp only [Bounds]
    omega
  · cases h

/-- **I15 (Finalize).** Finalize succeeds only on a bunker within the bounds. -/
theorem I15_finalize_checks_bounds (o : Oracle T) (s s' : State T) (c : T.Addr) (sg : Bool)
    (h : step o s (.finalize c sg) = .ok s') : Bounds s := by
  have hb := (step_finalize_ok h).2.2.2.1
  simp only [boundsOk, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hb
  unfold Bounds
  omega

/-- **I15.** Every successful instruction (SetThreshold included) keeps the bounds. -/
theorem I15_threshold_bounds_preserved (o : Oracle T) (s s' : State T) (i : Instr T)
    (hb : Bounds s) (h : step o s i = .ok s') : Bounds s' := by
  cases i with
  | addKey c sg idx raw =>
    obtain ⟨-, -, -, hi, k, -, -, -, rfl⟩ := step_addKey_ok h
    exact hb
  | finalize c sg =>
    obtain ⟨-, -, -, -, -, rfl⟩ := step_finalize_ok h
    exact hb
  | propose hash idx σ =>
    obtain ⟨-, hi, -, -, -, ⟨-, -, -, rfl⟩ | ⟨-, rfl⟩⟩ := step_propose_ok h <;> exact hb
  | approve idx σ =>
    obtain ⟨-, -, hi, -, -, -, -, rfl⟩ := step_approve_ok h
    exact hb
  | execute b c =>
    obtain ⟨ks, t, ⟨-, ht⟩, rfl⟩ := runAction_ok (step_execute_ok h).2.2.2.2.2
    dsimp only [Bounds] at *
    rcases ht with rfl | ht <;> omega
  | executeWithSigs es b c =>
    obtain ⟨ks, t, ⟨-, ht⟩, rfl⟩ := runAction_ok (step_executeWithSigs_ok h).2.2.2.2.2
    dsimp only [Bounds] at *
    rcases ht with rfl | ht <;> omega

/-! ## I16 -/

/-- **I16 (setup authority).** AddKey and Finalize succeed only when signed by the stored
    initializer, before Finalize; Finalize only with every one of the `key_count` slots
    present. -/
theorem I16_setup_gate (o : Oracle T) (s s' : State T) :
    (∀ c sg idx raw, step o s (.addKey c sg idx raw) = .ok s' →
      sg = true ∧ c = s.initializer ∧ s.finalized = false) ∧
    (∀ c sg, step o s (.finalize c sg) = .ok s' →
      sg = true ∧ c = s.initializer ∧ s.finalized = false ∧
      ∀ j : Slot, j.val < s.keyCount → s.present j = true) := by
  refine ⟨fun c sg idx raw h => ?_, fun c sg h => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := step_addKey_ok h
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2, h3, -, h5, -⟩ := step_finalize_ok h
    exact ⟨h1, h2, h3, h5⟩

/-- **I16 (freeze).** After Finalize, AddKey and Finalize never succeed; signed by the stored
    initializer they fail with `AlreadyFinalized` (otherwise with the earlier signer or
    authority error). -/
theorem I16_frozen_after_finalize (o : Oracle T) (s : State T) (hf : s.finalized = true) :
    (∀ c sg idx raw, succeeds o s (.addKey c sg idx raw) = false) ∧
    (∀ c sg, succeeds o s (.finalize c sg) = false) ∧
    (∀ idx raw, step o s (.addKey s.initializer true idx raw) =
      .error (.bunker .alreadyFinalized)) ∧
    step o s (.finalize s.initializer true) = .error (.bunker .alreadyFinalized) := by
  refine ⟨fun c sg idx raw => ?_, fun c sg => ?_, fun idx raw => ?_, ?_⟩
  · unfold succeeds
    split
    · rename_i s' hs
      have := (step_addKey_ok hs).2.2.1
      simp_all
    · rfl
  · unfold succeeds
    split
    · rename_i s' hs
      have := (step_finalize_ok hs).2.2.1
      simp_all
    · rfl
  · simp [step, checkSetup, hf]
  · simp [step, checkSetup, hf]

/-- **I16 (keys and threshold after Finalize).** On a finalized bunker every successful
    instruction keeps it finalized with the same initializer, key count and present slots, and
    a non-execution keeps the keys and the threshold. Which execution changes what:
    `I16_key_changes_by_action`. -/
theorem I16_only_executions_change_keys (o : Oracle T) (s s' : State T) (i : Instr T)
    (hf : s.finalized = true) (h : step o s i = .ok s') :
    s'.finalized = true ∧ s'.initializer = s.initializer ∧ s'.keyCount = s.keyCount ∧
    s'.present = s.present ∧
    (i.isExecution = false → s'.keys = s.keys ∧ s'.threshold = s.threshold) := by
  cases i with
  | addKey c sg idx raw =>
    have := (step_addKey_ok h).2.2.1
    simp_all
  | finalize c sg =>
    have := (step_finalize_ok h).2.2.1
    simp_all
  | propose hash idx σ =>
    obtain ⟨-, hi, -, -, -, ⟨-, -, -, rfl⟩ | ⟨-, rfl⟩⟩ := step_propose_ok h <;>
      exact ⟨hf, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | approve idx σ =>
    obtain ⟨-, -, hi, -, -, -, -, rfl⟩ := step_approve_ok h
    exact ⟨hf, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | execute b c =>
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok (step_execute_ok h).2.2.2.2.2
    exact ⟨hf, rfl, rfl, rfl, fun hx => by simp [Instr.isExecution] at hx⟩
  | executeWithSigs es b c =>
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok (step_executeWithSigs_ok h).2.2.2.2.2
    exact ⟨hf, rfl, rfl, rfl, fun hx => by simp [Instr.isExecution] at hx⟩

/-- **I16 (which execution changes what).** A successful Execute or ExecuteWithSigs of action
    bytes `b` decoded to `a`: a stake action leaves keys and threshold unchanged; ReplaceKey
    changes exactly its slot (in range) to the prepared form of its raw key, distinct from every
    other present key, and leaves the threshold; SetThreshold sets the threshold to its `t`
    (`1 ≤ t ≤ key_count`) and leaves the keys. With I1/I2 (quorum) and
    `I16_only_executions_change_keys`: after Finalize, keys and threshold change only through
    quorum-approved ReplaceKey and SetThreshold. -/
theorem I16_key_changes_by_action (o : Oracle T) (s s' : State T) (b : T.Bytes) (c : T.Ctx)
    (x : Instr T) (hx : x = .execute b c ∨ ∃ es, x = .executeWithSigs es b c)
    (h : step o s x = .ok s') :
    ∃ a, o.parse b c = .ok a ∧
      (a = .stake → s'.keys = s.keys ∧ s'.threshold = s.threshold) ∧
      (∀ idx raw, a = .replaceKey idx raw → s'.threshold = s.threshold ∧
        ∃ (hi : idx < 3) (k : T.Key), idx < s.keyCount ∧ o.prepare raw = .ok (some k) ∧
          (∀ j, j ≠ ⟨idx, hi⟩ → s.present j = true → s.keys j ≠ k) ∧
          s'.keys = setKey s.keys ⟨idx, hi⟩ k) ∧
      (∀ t, a = .setThreshold t →
        s'.keys = s.keys ∧ s'.threshold = t ∧ 1 ≤ t ∧ t ≤ s.keyCount) := by
  rcases hx with rfl | ⟨es, rfl⟩
  · exact runAction_spec (step_execute_ok h).2.2.2.2.2
  · exact runAction_spec (step_executeWithSigs_ok h).2.2.2.2.2

/-! ## I17 -/

/-- **I17 (finalized gate).** On an un-finalized bunker Propose, Approve, Execute and
    ExecuteWithSigs fail with `NotFinalized`. -/
theorem I17_finalized_gate (o : Oracle T) (s : State T) (hnf : s.finalized = false) :
    (∀ hash idx σ, step o s (.propose hash idx σ) = .error (.bunker .notFinalized)) ∧
    (∀ idx σ, step o s (.approve idx σ) = .error (.bunker .notFinalized)) ∧
    (∀ action ctx, step o s (.execute action ctx) = .error (.bunker .notFinalized)) ∧
    (∀ entries action ctx,
      step o s (.executeWithSigs entries action ctx) = .error (.bunker .notFinalized)) := by
  refine ⟨fun _ _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ _ => ?_⟩ <;> simp [step, hnf]

/-- **I17 (slot range).** A successful Propose or Approve names a present slot below
    `key_count` (ExecuteWithSigs: I2). -/
theorem I17_key_index_in_range (o : Oracle T) (s s' : State T) (idx : Nat) (σ : T.Sig) :
    (∀ hash, step o s (.propose hash idx σ) = .ok s' →
      ∃ hi : idx < 3, idx < s.keyCount ∧ s.present ⟨idx, hi⟩ = true) ∧
    (step o s (.approve idx σ) = .ok s' →
      ∃ hi : idx < 3, idx < s.keyCount ∧ s.present ⟨idx, hi⟩ = true) := by
  refine ⟨fun hash h => ?_, fun h => ?_⟩
  · obtain ⟨-, hi, hk, hp, -⟩ := step_propose_ok h
    exact ⟨hi, hk, hp⟩
  · obtain ⟨-, -, hi, hk, hp, -⟩ := step_approve_ok h
    exact ⟨hi, hk, hp⟩

end LeanBunker.Model
