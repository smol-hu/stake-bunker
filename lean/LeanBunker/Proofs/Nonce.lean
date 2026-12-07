/-
  LeanBunker.Proofs.Nonce — item 3 of layer ② (`docs/LEAN.md` §2; SPEC I5 on the real code): a
  successful Execute consumes exactly one nonce, `readU64 (bunker + 88 + 72)` after = before + 1.
-/
import LeanBunker.Proofs.Frames

open LeanSVM LeanSVM.Verify

namespace LeanBunker.Proofs

open Lib Frames

namespace Nonce

theorem bfail_ne_ok {α : Type} {e : BunkerError} {s s' : SvmState} {a : α} :
    ¬ (LeanBunker.fail e : SolanaM α) s = .ok a s' := by
  intro h; cases h

/-- What a successful `execute` did before calling `runAction`: the state `sr` it calls it in has
    every byte at or above the entry stack pointer unchanged, the same handler, at most 168 more
    bytes of stack used, and `next - 1` is the nonce read from the bunker in `sr`. -/
theorem execute_ok_prefix {views n ixPtr ixLen progId : UInt64} {s s' : SvmState}
    (hsp : 168 ≤ s.stackSp.toNat)
    (h : Execute.execute views n ixPtr ixLen progId s = .ok () s') :
    ∃ sr nonce, MemAbove s.stackSp.toNat s sr ∧ sr.cpiHandler = s.cpiHandler ∧
      sr.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ sr.stackSp.toNat + 168 ∧
      nonce = sr.readU64 (AccountView.dataPtr (s.readU64 (views + 0)) + OFF_NONCE) ∧
      Execute.runAction views n (ixPtr + 1) (ixLen - 1) (nonce + 1) sr = .ok () s' := by
  unfold Execute.execute at h
  simp only [bind_ok_iff] at h
  obtain ⟨hash, s1, h1, _, s2, h2, bunker, s3, h3, verifier, s4, h4, _, s5, h5, _, s6, h6, h⟩ := h
  obtain ⟨hbuf, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp h1
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h2
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h3
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h4
  have := checkVerifier_pureM _ _ _ _ h5; subst this
  have hb : hash.toNat + 32 = s.stackSp.toNat := by
    rw [hbuf, show ((32 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 32 by decide,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
    simp only [UInt64.reduceToNat]; omega
  have hlt := s.stackSp.toNat_lt
  obtain ⟨c6, -, l6, u6, m6⟩ := Frame.checkVoting (fun _ => False) _ _ _ _ _
    (by simp only; omega) h6
  simp only at c6 l6 u6 m6
  have M6 : MemAbove s.stackSp.toNat s s6 := fun x hx => m6 x (by omega) id
  obtain ⟨pending, s7, h7, h⟩ := h
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h7
  split at h
  case isFalse => simp only [bind_ok_iff] at h; obtain ⟨_, _, h, _⟩ := h; exact absurd h bfail_ne_ok
  simp only [bind_ok_iff] at h
  obtain ⟨_, s8, h8, _, s9, h9, _, s10, h10, _, s11, h11, h⟩ := h
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h8
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h9
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h10
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h11
  split at h
  · simp only [bind_ok_iff] at h; obtain ⟨_, _, h, _⟩ := h; exact absurd h bfail_ne_ok
  simp only [bind_ok_iff] at h
  obtain ⟨_, s12, h12, same, s13, h13, h⟩ := h
  have e13 := PureM.pubkeyEq _ _ _ _ _ h13
  rw [e13] at h
  obtain ⟨c12, -, l12, u12, m12⟩ := Frame.actionHash (inSpan hash 32) _ _ _
    (by have : (32:UInt64).toNat = 32 := rfl; omega) (fun _ h => h) _ _ _ (by omega) h12
  have M12 : MemAbove s.stackSp.toNat s s12 := fun x hx =>
    (m12 x (by omega) (fun hs => by unfold inSpan at hs; simp only [UInt64.reduceToNat] at hs; omega)).trans (M6 x hx)
  split at h
  case isFalse => simp only [bind_ok_iff] at h; obtain ⟨_, _, h, _⟩ := h; exact absurd h bfail_ne_ok
  simp only [bind_ok_iff] at h
  obtain ⟨nonce, s14, h14, _, s15, h15, h⟩ := h
  obtain ⟨rfl, e14⟩ := (loadU64_ok_iff _ _ _ _ _).mp h14
  subst s14
  obtain ⟨-, e15⟩ := (require_ok_iff _ _ _ _ _).mp h15
  subst s15
  exact ⟨s12, _, M12, c12.trans c6, by omega, by omega, rfl, h⟩

/-- The shared tail of `runAction`: after it, the nonce word holds `next`, provided the stake
    action leaves that word as it found it. -/
theorem tail_nonce {d next views : UInt64} {a : ActionView} {sK s' : SvmState}
    (hw : d.toNat + 80 ≤ 2 ^ 64)
    (hrun : ∀ sT, Execute.runStakeAction views a sT = .ok () s' →
      sT.stackSp = sK.stackSp → sT.cpiHandler = sK.cpiHandler →
      s'.readU64 (d + OFF_NONCE) = sT.readU64 (d + OFF_NONCE))
    (h : (do
      storeU64 d OFF_NONCE next
      storeU8 d OFF_PENDING 0
      storeU8 d OFF_APPROVALS 0
      Execute.runStakeAction views a : SolanaM Unit) sK = .ok () s') :
    s'.readU64 (d + OFF_NONCE) = next := by
  simp only [bind_ok_iff] at h
  obtain ⟨_, s1, h1, _, s2, h2, _, s3, h3, h4⟩ := h
  rw [storeU64_ok_iff] at h1; rw [storeU8_ok_iff] at h2 h3
  subst h1; subst h2; subst h3
  rw [hrun _ h4 rfl rfl]
  rw [readU64_writeU8_field_disj _ d 72 7 _ (by decide) (by simp only [UInt64.reduceToNat]; omega)
      (by simp only [UInt64.reduceToNat]; omega),
    readU64_writeU8_field_disj _ d 72 6 _ (by decide) (by simp only [UInt64.reduceToNat]; omega)
      (by simp only [UInt64.reduceToNat]; omega),
    readU64_writeU64_same']

theorem runStakeAction_key {views : UInt64} {a : ActionView} {s s' : SvmState}
    (ht : a.tag = 3 ∨ a.tag = 4) (h : Execute.runStakeAction views a s = .ok () s') : s' = s := by
  unfold Execute.runStakeAction at h
  rcases ht with ht | ht <;>
    simp [ht, Action.TAG_WITHDRAW, Action.TAG_AUTHORIZE_WITHDRAWER, Action.TAG_SET_LOCKUP] at h <;>
    first | exact h.symm | exact h

end Nonce

open Nonce in
/-- **Item 3 (SPEC I5 on the real code).** If `execute` succeeds, the bunker's nonce
    (`u64` at `bunker + 88 + 72`, the bunker being the first account view) is one more than
    before. Hypotheses: the account views array and the bunker's nonce word lie at or above the
    stack pointer and do not wrap, 776 bytes of stack (`Assumptions.accounts_above_stack`,
    `Assumptions.stack_has_room`), and the ASSUMPTION `hcallee` that the CPI callee model
    proposes no change to the bunker's nonce bytes (`Assumptions.callee_proposes_no_nonce_change`).
    `hcallee` is an assumption about callee behaviour, stronger than the Agave ownership rule and
    not enforced by the runtime (which restricts only which proposed bytes are committed); it
    excludes an adversarial callee by assumption. Pinning the stake CPI's target is not proved. -/
theorem execute_success_bumps_nonce (views n ixPtr ixLen progId : UInt64) (s s' : SvmState)
    (hsp : 776 ≤ s.stackSp.toNat)
    (hv : s.stackSp.toNat ≤ views.toNat) (hvw : views.toNat + 8 ≤ 2 ^ 64)
    (hn : s.stackSp.toNat ≤ (AccountView.dataPtr (s.readU64 views)).toNat)
    (hnw : (AccountView.dataPtr (s.readU64 views)).toNat + 80 ≤ 2 ^ 64)
    (hcallee : ∀ mem inv x, inSpanNat (AccountView.dataPtr (s.readU64 views) + OFF_NONCE) 8 x →
      (s.cpiHandler mem inv).2 x = mem x)
    (h : Execute.execute views n ixPtr ixLen progId s = .ok () s') :
    s'.readU64 (AccountView.dataPtr (s.readU64 views) + OFF_NONCE) =
      s.readU64 (AccountView.dataPtr (s.readU64 views) + OFF_NONCE) + 1 := by
  obtain ⟨sr, nonce, M, c, l, u, hnonce, hr⟩ := execute_ok_prefix (by omega) h
  rw [u64_add_0] at hnonce
  have e72 : (AccountView.dataPtr (s.readU64 views) + OFF_NONCE).toNat =
      (AccountView.dataPtr (s.readU64 views)).toNat + 72 :=
    u64_add_toNat_noWrap (by simp only [OFF_NONCE, UInt64.reduceToNat]; omega)
  rw [M.readU64 (by omega) (by omega)] at hnonce
  subst hnonce
  unfold Execute.runAction at hr
  simp only [bind_ok_iff] at hr
  obtain ⟨bk, s1, h1, vf, s2, h2, _, s3, h3, tag, s4, h4, _, s5, h5, _, s6, h6, _, s7, h7,
    a, s8, h8, hr⟩ := hr
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h1
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h2
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h3
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h4
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h5
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h6
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h7
  have := decode_pureM _ _ _ _ _ h8; subst this
  rw [u64_add_0, M.readU64 hv hvw] at hr
  split at hr
  · rename_i ht
    rw [bind_ok_iff] at hr
    obtain ⟨_, sK, _, hr⟩ := hr
    exact tail_nonce (by omega) (fun sT hT _ _ => by
      rw [runStakeAction_key (Or.inl (beq_iff_eq.mp ht)) hT]) hr
  split at hr
  · rename_i _ ht
    rw [bind_ok_iff] at hr
    obtain ⟨_, sK, _, hr⟩ := hr
    exact tail_nonce (by omega) (fun sT hT _ _ => by
      rw [runStakeAction_key (Or.inr (beq_iff_eq.mp ht)) hT]) hr
  · refine tail_nonce (sK := s8) (by omega) (fun sT hT hsp' hc => ?_) hr
    obtain ⟨-, -, -, -, hm⟩ := FrameH.runStakeAction
      (fun x => inSpanNat (AccountView.dataPtr (s.readU64 views) + OFF_NONCE) 8 x) (fun _ => False)
      views a sT () s' (by rw [hsp']; omega) (by rw [hc, c]; exact hcallee) hT
    refine readU64_eq_of_memEqRange (by omega) fun x hx => hm x ?_ ?_ id
    · rw [hsp']; unfold inSpan at hx; simp only [UInt64.reduceToNat] at hx; omega
    · unfold inSpan at hx; unfold inSpanNat; simpa using hx


end LeanBunker.Proofs
