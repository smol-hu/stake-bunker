/-
  LeanBunker.Proofs.Custody — item 2 of layer ② (SPEC I10 on the real code): Execute and
  ExecuteWithSigs reach no CPI at all (so in particular no stake CPI signed by the bunker) unless
  their quorum and hash checks pass; the only CPIs either makes before its shared tail
  `runAction` are ExecuteWithSigs's per-entry signature checks.
-/
import LeanBunker.Proofs.Frames

open LeanSVM LeanSVM.Verify

namespace LeanBunker.Proofs

open Lib Frames VerifierPin

namespace Custody

theorem bfail_hfree {α : Type} (e : BunkerError) : HFree (LeanBunker.fail e : SolanaM α) :=
  HFree.fail _

theorem bfail_ne_ok {α : Type} {e : BunkerError} {s s' : SvmState} {a : α} :
    ¬ (LeanBunker.fail e : SolanaM α) s = .ok a s' := by
  intro h; cases h

/-- A branch that starts by failing reaches no CPI. -/
theorem failBranch' {β : Type} {P : (UInt64 → UInt8) → CpiInvocation → Prop} {e : BunkerError}
    {f : Unit → SolanaM β} {s : SvmState} :
    DependsOnly P (LeanBunker.fail e >>= f) s :=
  DependsOnly.bind_free (bfail_hfree e) fun _ _ h => absurd h bfail_ne_ok

macro "failBranch" : term => `(failBranch')

theorem checkVerifier_hfree (a : AccountView) : HFree (checkVerifier a) := by
  unfold checkVerifier; have := keyIs_hfree; hfree

theorem checkVoting_hfree (a p : UInt64) : HFree (Vote.checkVoting a p) := by
  unfold Vote.checkVoting checkBunker writeBunkerSigner
  have := keyIs_hfree; have := bfail_hfree (α := Unit); hfree

theorem isWritable_hfree (a : AccountView) : HFree (AccountView.isWritable a) := by
  unfold AccountView.isWritable; hfree

theorem actionHash_hfree (p l o : UInt64) : HFree (Execute.actionHash p l o) := by
  unfold Execute.actionHash; hfree

theorem MemAbove.readBytes {lo : Nat} {s s' : SvmState} (h : MemAbove lo s s') {p : UInt64}
    (n : Nat) (hp : lo ≤ p.toNat) (hw : p.toNat + n ≤ 2 ^ 64) :
    s'.readBytes p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [SvmState.readBytes]
    rw [h.readU8 hp]
    by_cases hk : k = 0
    · subst hk; rfl
    · rw [ih (by rw [u64_add_toNat_noWrap (by simp; omega)]; simp; omega)
        (by rw [u64_add_toNat_noWrap (by simp; omega)]; simp; omega)]

/-- What a successful `actionHash p len out` leaves at `out`: the sha256 of `p[0..len)` (read
    in the state it started from), as `keyIs`/`pubkeyEq` read 32 bytes. -/
theorem actionHash_ok {p len out : UInt64} {s s' : SvmState} {u : Unit}
    (hsp : 16 ≤ s.stackSp.toNat) (hout : out.toNat + 32 ≤ 2 ^ 64)
    (hp : s.stackSp.toNat ≤ p.toNat) (hpw : p.toNat + len.toNat ≤ 2 ^ 64)
    (h : Execute.actionHash p len out s = .ok u s') :
    readPubkey s' out = wordsLE (Sha256.hash (s.readBytes p len.toNat)) := by
  unfold Execute.actionHash at h
  simp only [bind_ok_iff] at h
  obtain ⟨desc, s1, h1, _, s2, h2, _, s3, h3, rc, s4, h4, h5⟩ := h
  obtain ⟨hbuf, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp h1
  rw [storeU64_ok_iff] at h2 h3
  subst h2; subst h3
  have hlt := s.stackSp.toNat_lt
  have hb : desc.toNat + 16 = s.stackSp.toNat := by
    rw [hbuf, show ((16 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 16 by decide,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]
    simp only [UInt64.reduceToNat]; omega
  unfold LeanSVM.sha256 sysSha256 at h4
  split at h4
  · cases h4; obtain ⟨h, -⟩ := (require_ok_iff _ _ _ _ _).mp h5; simp at h
  · cases h4
    obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h5
    rw [readPubkey_writeBytes32 _ _ _ (Sha256.hash_length _) hout]
    congr 2
    simp only [UInt64.reduceToNat, SvmState.readSliceVec, List.append_nil]
    have e8 : (desc + 0 + 8).toNat = desc.toNat + 8 := by
      rw [u64_add_0]; exact u64_add_toNat_noWrap (by simp; omega)
    have r1 : ∀ t : SvmState, ((t.writeU64 (desc + 0) p).writeU64 (desc + 8) len).readU64 desc = p := by
      intro t
      rw [readU64_writeU64_disjoint_span _ _ _ _ (by simp; omega) (by omega)
        (by unfold spansDisjoint; simp; omega), u64_add_0, readU64_writeU64_same']
    have r2 : ∀ t : SvmState,
        ((t.writeU64 (desc + 0) p).writeU64 (desc + 8) len).readU64 (desc + 8) = len := by
      intro t; rw [readU64_writeU64_same']
    rw [r1, r2]
    refine MemAbove.readBytes (lo := s.stackSp.toNat) ?_ _ hp hpw
    have m1 := MemAbove.writeU64 (lo := s.stackSp.toNat) { s with stackSp := desc } (desc + 0) p
      (by rw [u64_add_0]; omega)
    have m2 := MemAbove.writeU64 (lo := s.stackSp.toNat)
      ({ s with stackSp := desc }.writeU64 (desc + 0) p) (desc + 8) len
      (by rw [u64_add_toNat_noWrap (by simp; omega)]; simp; omega)
    exact fun x hx => (m2 x hx).trans (m1 x hx)

end Custody

/-- Execute's authority, read from the state `s` it starts in (bunker = first account view,
    `d` its data): a pending proposal (`pending == 1`), at least `threshold` approvals among the
    present slots below `key_count`, and `sha256(action bytes) == pending_hash`, the action bytes
    being the instruction data after the tag. -/
def ExecuteAuthorized (s : SvmState) (views ixPtr ixLen : UInt64) : Prop :=
  let d := AccountView.dataPtr (s.readU64 views)
  s.readU8 (d + OFF_PENDING) = 1 ∧
    ¬ Execute.popcount8 ((s.readU8 (d + OFF_APPROVALS)).toUInt64 &&&
        (s.readU8 (d + OFF_KEY_PRESENT)).toUInt64 &&&
        (((1 : UInt64) <<< (s.readU8 (d + OFF_KEY_COUNT)).toUInt64) - 1)) <
      (s.readU8 (d + OFF_THRESHOLD)).toUInt64 ∧
    wordsLE (Sha256.hash (s.readBytes (ixPtr + 1) (ixLen - 1).toNat)) =
      readPubkey s (d + OFF_PENDING_HASH)

open Custody in
/-- **Item 2, Execute half (SPEC I10).** From any state `s` where Execute's authority does NOT
    hold (`ExecuteAuthorized`), the outcome of `execute` is the same under every CPI handler:
    it reaches no CPI at all, so in particular no stake-program CPI and no bunker PDA signature.
    Hypotheses (layout, `Assumptions.accounts_above_stack` / `stack_has_room`): the views array,
    the bunker's 3192 data bytes and the action bytes lie at or above the stack pointer without
    wrapping, 168 bytes of stack. -/
theorem execute_no_cpi_unless_authorized (views n ixPtr ixLen progId : UInt64) (s : SvmState)
    (hsp : 168 ≤ s.stackSp.toNat)
    (hv : s.stackSp.toNat ≤ views.toNat) (hvw : views.toNat + 8 ≤ 2 ^ 64)
    (hd : s.stackSp.toNat ≤ (AccountView.dataPtr (s.readU64 views)).toNat)
    (hdw : (AccountView.dataPtr (s.readU64 views)).toNat + 3192 ≤ 2 ^ 64)
    (hp : s.stackSp.toNat ≤ (ixPtr + 1).toNat) (hpw : (ixPtr + 1).toNat + (ixLen - 1).toNat ≤ 2 ^ 64)
    (hna : ¬ ExecuteAuthorized s views ixPtr ixLen) :
    DependsOnly (fun _ _ => False) (Execute.execute views n ixPtr ixLen progId) s := by
  unfold Execute.execute
  have hlt := s.stackSp.toNat_lt
  refine DependsOnly.bind_free (HFree.stackAlloc _) fun hash s1 h1 => ?_
  obtain ⟨hbuf, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp h1
  have hb : hash.toNat + 32 = s.stackSp.toNat := by
    rw [hbuf, show ((32 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 32 by decide,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
    simp only [UInt64.reduceToNat]; omega
  refine DependsOnly.bind_free (HFree.require _ _) fun _ s2 h2 => ?_
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h2
  refine DependsOnly.bind_free (HFree.loadU64 _ _) fun bunker s3 h3 => ?_
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h3
  rw [show ({ s with stackSp := hash } : SvmState).readU64 (views + 0) = s.readU64 views by
    rw [u64_add_0]; rfl]
  refine DependsOnly.bind_free (HFree.loadU64 _ _) fun verifier s4 h4 => ?_
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h4
  refine DependsOnly.bind_free (checkVerifier_hfree _) fun _ s5 h5 => ?_
  have := checkVerifier_pureM _ _ _ _ h5; subst this
  refine DependsOnly.bind_free (checkVoting_hfree _ _) fun _ s6 h6 => ?_
  obtain ⟨-, -, l6, u6, m6⟩ := Frame.checkVoting (fun _ => False) _ _ _ _ _
    (by simp only; omega) h6
  simp only at l6 u6 m6
  have M6 : MemAbove s.stackSp.toNat s s6 := fun x hx => m6 x (by omega) id
  have hd' : ∀ k : UInt64, k.toNat < 3192 →
      (AccountView.dataPtr (s.readU64 views) + k).toNat =
        (AccountView.dataPtr (s.readU64 views)).toNat + k.toNat := fun k hk =>
    u64_add_toNat_noWrap (by omega)
  have r8 : ∀ k : UInt64, k.toNat < 3192 →
      s6.readU8 (AccountView.dataPtr (s.readU64 views) + k) =
        s.readU8 (AccountView.dataPtr (s.readU64 views) + k) := fun k hk =>
    M6.readU8 (by rw [hd' k hk]; omega)
  refine DependsOnly.bind_free (HFree.loadU8 _ _) fun pending s7 h7 => ?_
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h7
  try dsimp only
  split
  case isFalse => exact failBranch
  rename_i hpend
  refine DependsOnly.bind_free (HFree.loadU8 _ _) fun appr s8 h8 => ?_
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h8
  refine DependsOnly.bind_free (HFree.loadU8 _ _) fun pres s9 h9 => ?_
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h9
  refine DependsOnly.bind_free (HFree.loadU8 _ _) fun kc s10 h10 => ?_
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h10
  refine DependsOnly.bind_free (HFree.loadU8 _ _) fun thr s11 h11 => ?_
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h11
  try dsimp only
  split
  case isTrue => exact failBranch
  rename_i hq
  refine DependsOnly.bind_free (actionHash_hfree _ _ _) fun _ s12 h12 => ?_
  have hh := actionHash_ok (h := h12) (hsp := by omega) (hout := by omega) (hp := by omega)
    (hpw := hpw)
  obtain ⟨-, -, l12, u12, m12⟩ := Frame.actionHash (inSpan hash 32) _ _ _
    (by have : (32:UInt64).toNat = 32 := rfl; omega) (fun _ h => h) _ _ _ (by omega) h12
  have M12 : MemAbove s.stackSp.toNat s s12 := fun x hx =>
    (m12 x (by omega) (fun hs => by unfold inSpan at hs; simp only [UInt64.reduceToNat] at hs; omega)).trans (M6 x hx)
  refine DependsOnly.bind_free (HFree.pubkeyEq _ _) fun same s13 h13 => ?_
  obtain ⟨hsm, rfl⟩ := (pubkeyEq_ok_iff _ _ _ _ _).mp h13
  split
  case isFalse => exact failBranch
  rename_i hsame
  exfalso
  apply hna
  refine ⟨?_, ?_, ?_⟩
  · rw [← r8 _ (by decide)]; exact beq_iff_eq.mp hpend
  · rw [← r8 OFF_APPROVALS (by decide), ← r8 OFF_KEY_PRESENT (by decide),
      ← r8 OFF_KEY_COUNT (by decide), ← r8 OFF_THRESHOLD (by decide)]
    exact hq
  · have := of_decide_eq_true (hsm ▸ hsame)
    rw [hh, M12.readPubkey (by rw [hd' _ (by decide)]; omega) (by rw [hd' _ (by decide)]; simp only [OFF_PENDING_HASH, UInt64.reduceToNat]; omega)] at this
    rw [Custody.MemAbove.readBytes M6 _ hp hpw] at this
    exact this



open Custody in
/-- **Item 2, ExecuteWithSigs half (SPEC I10).** From any state `s` where the instruction carries
    fewer signature entries (`count`, the byte after the tag) than the bunker's `threshold`, the
    outcome of `executeWithSigs` is the same under every CPI handler: it reaches no CPI at all —
    neither a verifier CPI nor the stake CPI. (With `count ≥ threshold` it CPIs the verifier once
    per entry in `verifyEntries`, and reaches `runAction`, the only place with a stake CPI, only
    after `verifyEntries` returned; see `docs/LEAN.md` for what is not proved about that part.)
    Hypotheses: the bunker's data lies at or above the stack pointer without wrapping, 168 bytes
    of stack. -/
theorem executeWithSigs_no_cpi_below_threshold (views n ixPtr ixLen progId : UInt64)
    (s : SvmState) (hsp : 168 ≤ s.stackSp.toNat)
    (hd : s.stackSp.toNat ≤ (AccountView.dataPtr (s.readU64 views)).toNat)
    (hdw : (AccountView.dataPtr (s.readU64 views)).toNat + 3192 ≤ 2 ^ 64)
    (hlow : (s.readU8 (ixPtr + 1)).toUInt64 <
      (s.readU8 (AccountView.dataPtr (s.readU64 views) + OFF_THRESHOLD)).toUInt64) :
    DependsOnly (fun _ _ => False) (Execute.executeWithSigs views n ixPtr ixLen progId) s := by
  unfold Execute.executeWithSigs
  have hlt := s.stackSp.toNat_lt
  refine DependsOnly.bind_free (HFree.stackAlloc _) fun hash s1 h1 => ?_
  obtain ⟨hbuf, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp h1
  have hb : hash.toNat + 32 = s.stackSp.toNat := by
    rw [hbuf, show ((32 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 32 by decide,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
    simp only [UInt64.reduceToNat]; omega
  refine DependsOnly.bind_free (HFree.require _ _) fun _ s2 h2 => ?_
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h2
  refine DependsOnly.bind_free (HFree.loadU64 _ _) fun bunker s3 h3 => ?_
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h3
  rw [show ({ s with stackSp := hash } : SvmState).readU64 (views + 0) = s.readU64 views by
    rw [u64_add_0]; rfl]
  refine DependsOnly.bind_free (HFree.loadU64 _ _) fun verifier s4 h4 => ?_
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h4
  refine DependsOnly.bind_free (checkVerifier_hfree _) fun _ s5 h5 => ?_
  have := checkVerifier_pureM _ _ _ _ h5; subst this
  refine DependsOnly.bind_free (isWritable_hfree _) fun _ s6 h6 => ?_
  have := PureM.isWritable _ _ _ _ h6; subst this
  refine DependsOnly.bind_free (HFree.require _ _) fun _ s7 h7 => ?_
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h7
  refine DependsOnly.bind_free (HFree.pubkeyEq _ _) fun _ s8 h8 => ?_
  have := PureM.pubkeyEq _ _ _ _ _ h8; subst this
  refine DependsOnly.bind_free (HFree.require _ _) fun _ s9 h9 => ?_
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h9
  refine DependsOnly.bind_free (HFree.require _ _) fun _ s10 h10 => ?_
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h10
  refine DependsOnly.bind_free (HFree.loadU8 _ _) fun countByte s11 h11 => ?_
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h11
  refine DependsOnly.bind_free (HFree.require _ _) fun _ s12 h12 => ?_
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h12
  refine DependsOnly.bind_free (checkVoting_hfree _ _) fun _ s13 h13 => ?_
  obtain ⟨-, -, l13, u13, m13⟩ := Frame.checkVoting (fun _ => False) _ _ _ _ _
    (by simp only; omega) h13
  simp only at l13 u13 m13
  refine DependsOnly.bind_free (HFree.loadU8 _ _) fun kc s14 h14 => ?_
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h14
  refine DependsOnly.bind_free (HFree.loadU8 _ _) fun thr s15 h15 => ?_
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h15
  refine DependsOnly.bind_free (HFree.require _ _) fun _ s16 h16 => ?_
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h16
  split
  case isTrue => exact failBranch
  rename_i hge
  exfalso
  apply hge
  have e3 : (AccountView.dataPtr (s.readU64 views) + OFF_THRESHOLD).toNat =
      (AccountView.dataPtr (s.readU64 views)).toNat + 3 :=
    u64_add_toNat_noWrap (by simp only [OFF_THRESHOLD, UInt64.reduceToNat]; omega)
  have := m13 (AccountView.dataPtr (s.readU64 views) + OFF_THRESHOLD) (by omega) id
  unfold SvmState.readU8 at hlow ⊢
  rw [this]
  exact hlow


/-- **Item 2 (SPEC I10, design §6) — what is proved.** Neither Execute nor ExecuteWithSigs
    reaches ANY CPI — so in particular no stake-program CPI and no use of the bunker PDA's signer
    seeds — unless its quorum checks pass: Execute needs a pending proposal, `threshold`
    approvals among present slots and `sha256(action) == pending_hash` (`ExecuteAuthorized`, read
    from the state the instruction starts in); ExecuteWithSigs needs `count ≥ threshold`.
    "Reaches no CPI" is `DependsOnly (fun _ _ => False)`: the outcome is identical under every
    CPI handler. NOT covered here (see `docs/LEAN.md`): that the stake CPI, once reached,
    targets `STAKE_PROGRAM_ID` and signs with exactly the bunker's seeds; and, for
    ExecuteWithSigs with `count ≥ threshold`, that `runAction` is reached only when every
    entry's verifier CPI answered "valid" (by the code's sequencing it runs after
    `verifyEntries` returns, but no theorem here states it). -/
theorem stake_cpi_only_after_quorum :
    (∀ (views n ixPtr ixLen progId : UInt64) (s : SvmState),
      168 ≤ s.stackSp.toNat →
      s.stackSp.toNat ≤ views.toNat → views.toNat + 8 ≤ 2 ^ 64 →
      s.stackSp.toNat ≤ (AccountView.dataPtr (s.readU64 views)).toNat →
      (AccountView.dataPtr (s.readU64 views)).toNat + 3192 ≤ 2 ^ 64 →
      s.stackSp.toNat ≤ (ixPtr + 1).toNat →
      (ixPtr + 1).toNat + (ixLen - 1).toNat ≤ 2 ^ 64 →
      ¬ ExecuteAuthorized s views ixPtr ixLen →
      DependsOnly (fun _ _ => False) (Execute.execute views n ixPtr ixLen progId) s) ∧
    (∀ (views n ixPtr ixLen progId : UInt64) (s : SvmState),
      168 ≤ s.stackSp.toNat →
      s.stackSp.toNat ≤ (AccountView.dataPtr (s.readU64 views)).toNat →
      (AccountView.dataPtr (s.readU64 views)).toNat + 3192 ≤ 2 ^ 64 →
      (s.readU8 (ixPtr + 1)).toUInt64 <
        (s.readU8 (AccountView.dataPtr (s.readU64 views) + OFF_THRESHOLD)).toUInt64 →
      DependsOnly (fun _ _ => False) (Execute.executeWithSigs views n ixPtr ixLen progId) s) :=
  ⟨execute_no_cpi_unless_authorized, executeWithSigs_no_cpi_below_threshold⟩

end LeanBunker.Proofs
