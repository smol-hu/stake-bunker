/-
  LeanBunker.Proofs.Frames — success-path footprints (`Frame`, and `FrameH` for code that makes
  CPIs) of the bunker functions the Execute proofs walk through.

  `FrameH R d m` is `Frame R d m` for code that may make CPIs: it additionally assumes that the
  state's handler proposes no change to any byte outside `R` (for every memory and invocation),
  and then concludes the same footprint. lean-svm commits a CPI's proposed memory only inside the
  callee-writable windows, so a CPI changes no byte the handler does not propose to change.
-/
import LeanBunker.Proofs.Basic
import LeanBunker.Proofs.VerifierPin
import LeanBunker.Handlers.Execute

open LeanSVM LeanSVM.Verify

namespace LeanBunker.Proofs

open Lib

/-- `Frame R d m` for code that may make CPIs, restricted to the bytes in `H`: under a handler
    that proposes no change to any byte in `H` (for every memory and invocation), a successful run
    keeps the handler and caller id, lowers the stack pointer by at most `d`, and changes no byte
    of `H` at or above the entry stack pointer outside `R`. -/
def FrameH {α : Type} (H R : UInt64 → Prop) (d : Nat) (m : SolanaM α) : Prop :=
  ∀ s a s', d ≤ s.stackSp.toNat →
    (∀ mem inv x, H x → (s.cpiHandler mem inv).2 x = mem x) → m s = .ok a s' →
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + d ∧
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → H x → ¬ R x → s'.mem x = s.mem x

namespace Frames

/-- Close a span-inclusion side goal (`∀ x, inSpan … x → … ∨ inSpan buf n x`) by arithmetic. -/
macro "span" : tactic => `(tactic| (intro x hx; first | (right; unfold inSpan inSpanNat at *; simp only [UInt64.toNat_add, UInt64.reduceToNat] at *; omega) | (unfold inSpan inSpanNat at *; simp only [UInt64.toNat_add, UInt64.reduceToNat] at *; omega)))

/-- Close a no-wrap side goal by arithmetic. -/
macro "nowrap" : tactic => `(tactic| (simp only [UInt64.toNat_add, UInt64.reduceToNat] at *; omega))

theorem Frame.bind0 {α β : Type} {R : UInt64 → Prop} {d : Nat} {m : SolanaM α}
    {f : α → SolanaM β} (hm : Frame R 0 m) (hf : ∀ a, Frame R d (f a)) :
    Frame R d (m >>= f) := by
  have := Frame.bind hm hf; simpa using this

theorem Frame.pureM_bind {α β : Type} {R : UInt64 → Prop} {d : Nat} {m : SolanaM α}
    {f : α → SolanaM β} (hm : PureM m) (hf : ∀ a, Frame R d (f a)) :
    Frame R d (m >>= f) := Frame.bind0 (Frame.of_pureM R 0 hm) hf

theorem Frame.false {α : Type} {R : UInt64 → Prop} {d : Nat} {m : SolanaM α}
    (h : Frame (fun _ => False) d m) : Frame R d m := Frame.mono h (fun _ h => h.elim) (Nat.le_refl _)

/-! ### `FrameH` combinators -/

theorem FrameH.of_frame {α : Type} {H R : UInt64 → Prop} {d : Nat} {m : SolanaM α}
    (h : Frame R d m) : FrameH H R d m := fun s a s' hd _ hr => by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h s a s' hd hr
  exact ⟨h1, h2, h3, h4, fun x hx _ hn => h5 x hx hn⟩

theorem FrameH.mono {α : Type} {H R1 R2 : UInt64 → Prop} {d1 d2 : Nat} {m : SolanaM α}
    (h : FrameH H R1 d1 m) (hR : ∀ x, R1 x → R2 x) (hd : d1 ≤ d2) : FrameH H R2 d2 m := by
  intro s a s' hd2 hh hr
  obtain ⟨h1, h2, h3, h4, h5⟩ := h s a s' (Nat.le_trans hd hd2) hh hr
  exact ⟨h1, h2, h3, by omega, fun x hx hH hn => h5 x hx hH (fun r => hn (hR x r))⟩

theorem FrameH.bind {α β : Type} {H R : UInt64 → Prop} {d1 d2 : Nat} {m : SolanaM α}
    {f : α → SolanaM β} (hm : FrameH H R d1 m) (hf : ∀ a, FrameH H R d2 (f a)) :
    FrameH H R (d1 + d2) (m >>= f) := by
  intro s b s'' hd hh hr
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff m f b s s'').mp hr
  obtain ⟨c1, p1, l1, u1, m1⟩ := hm s a s1 (by omega) hh h1
  obtain ⟨c2, p2, l2, u2, m2⟩ := hf a s1 b s'' (by omega) (by rw [c1]; exact hh) h2
  exact ⟨c2.trans c1, p2.trans p1, Nat.le_trans l2 l1, by omega,
    fun x hx hH hn => (m2 x (by omega) hH hn).trans (m1 x hx hH hn)⟩

theorem FrameH.bind0 {α β : Type} {H R : UInt64 → Prop} {d : Nat} {m : SolanaM α}
    {f : α → SolanaM β} (hm : FrameH H R 0 m) (hf : ∀ a, FrameH H R d (f a)) :
    FrameH H R d (m >>= f) := by
  have := FrameH.bind hm hf; simpa using this

theorem FrameH.stackAlloc_bind {β : Type} {H R : UInt64 → Prop} {d : Nat} (n : UInt64)
    (h8 : (n + 7) &&& 0xFFFFFFFFFFFFFFF8 = n) {f : Ptr → SolanaM β}
    (hf : ∀ buf, buf.toNat + n.toNat ≤ 2 ^ 64 →
      FrameH H (fun x => R x ∨ inSpan buf n x) d (f buf)) :
    FrameH H R (n.toNat + d) (LeanSVM.stackAlloc n >>= f) := by
  intro s b s'' hd hh hr
  obtain ⟨buf, s1, h1, h2⟩ := (bind_ok_iff _ f b s s'').mp hr
  obtain ⟨hbuf, rfl⟩ := (stackAlloc_ok_iff n buf s s1).mp h1
  rw [h8] at hbuf
  have hlt := s.stackSp.toNat_lt
  have hb : buf.toNat = s.stackSp.toNat - n.toNat := by
    rw [hbuf, UInt64.toNat_sub_of_le]; exact UInt64.le_iff_toNat_le.mpr (by omega)
  obtain ⟨c2, p2, l2, u2, m2⟩ := hf buf (by omega) { s with stackSp := buf } b s'' (by simp only; omega) hh h2
  simp only at c2 p2 l2 u2 m2
  refine ⟨c2, p2, by omega, by omega, fun x hx hH hn => ?_⟩
  refine m2 x (by omega) hH ?_
  rintro (hR | hS)
  · exact hn hR
  · unfold inSpan at hS; omega

theorem FrameH.ite {α : Type} {H R : UInt64 → Prop} {d : Nat} (c : Prop) [Decidable c]
    {t e : SolanaM α} (ht : FrameH H R d t) (he : FrameH H R d e) :
    FrameH H R d (if c then t else e) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

theorem FrameH.invoke (H R : UInt64 → Prop) (d : Nat) (ix ip il sp sl : UInt64) :
    FrameH H R d (sysInvokeSignedC ix ip il sp sl) := by
  intro s rc s' _ hh hr
  have hk := DependsOnly.invoke_keeps ix ip il sp sl s s' rc hr
  unfold sysInvokeSignedC at hr
  refine ⟨hk, ?_⟩
  repeat' (first | (split at hr) | (dsimp only at hr))
  all_goals (simp only [SvmStep.ok.injEq] at hr; obtain ⟨-, rfl⟩ := hr)
  all_goals first
    | exact ⟨rfl, Nat.le_refl _, Nat.le_add_right _ _, fun _ _ _ _ => rfl⟩
    | refine ⟨rfl, Nat.le_refl _, Nat.le_add_right _ _, fun x _ hH _ => ?_⟩
      simp only
      split
      · exact hh _ _ x hH
      · rfl

/-! ### Frames of syscalls and bunker functions (no CPI) -/

theorem writeBytes_eq (s : SvmState) (a : UInt64) (bs : List UInt8) :
    s.writeBytes a bs = { s with mem := (s.writeBytes a bs).mem } := by
  induction bs generalizing s a with
  | nil => rfl
  | cons b rest ih => simp only [SvmState.writeBytes]; rw [ih]; rfl

theorem Frame.writeBytesStep {R : UInt64 → Prop} (d : Nat) (out : UInt64) (bs : List UInt8)
    (hl : bs.length = 32) (hw : out.toNat + 32 ≤ 2 ^ 64) (hR : ∀ x, inSpan out 32 x → R x)
    (s : SvmState) :
    d ≤ s.stackSp.toNat →
    let s' := s.writeBytes out bs
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + d ∧
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → ¬ R x → s'.mem x = s.mem x := by
  intro _
  simp only
  rw [writeBytes_eq]
  refine ⟨rfl, rfl, Nat.le_refl _, Nat.le_add_right _ _, fun x _ hn => ?_⟩
  simp only
  refine SvmState.writeBytes_mem_outside s out bs x (by omega) ?_
  rw [hl]
  rcases Nat.lt_or_ge x.toNat out.toNat with h | h
  · exact Or.inl h
  rcases Nat.lt_or_ge x.toNat (out.toNat + 32) with h2 | h2
  · exact absurd (hR x ⟨h, by simp; omega⟩) hn
  · exact Or.inr h2

theorem Frame.sha256 (R : UInt64 → Prop) (d : Nat) (v n out : UInt64)
    (hw : out.toNat + 32 ≤ 2 ^ 64) (hR : ∀ x, inSpan out 32 x → R x) :
    Frame R d (LeanSVM.sha256 v n out) := by
  intro s a s' hd hr
  unfold LeanSVM.sha256 sysSha256 at hr
  split at hr
  · cases hr; exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_add_right _ _, fun _ _ _ => rfl⟩
  · cases hr
    exact Frame.writeBytesStep d out _ (Sha256.hash_length _) hw hR s hd

theorem Frame.createProgramAddress (R : UInt64 → Prop) (d : Nat) (sp sl pid out : UInt64)
    (hw : out.toNat + 32 ≤ 2 ^ 64) (hR : ∀ x, inSpan out 32 x → R x) :
    Frame R d (LeanSVM.createProgramAddress sp sl pid out) := by
  intro s a s' hd hr
  unfold LeanSVM.createProgramAddress sysCreateProgramAddress at hr
  repeat' (first | (split at hr) | (dsimp only at hr))
  all_goals cases hr
  all_goals first
    | exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_add_right _ _, fun _ _ _ => rfl⟩
    | exact Frame.writeBytesStep d out _ (Sha256.hash_length _) hw hR s hd

theorem Frame.rawStoreU64 (R : UInt64 → Prop) (d : Nat) (p v : UInt64)
    (hw : p.toNat + 8 ≤ 2 ^ 64) (hR : ∀ x, inSpan p 8 x → R x) :
    Frame R d (LeanSVM.rawStoreU64 p v) :=
  Frame.of_writesWithin d (WritesWithin.weaken hR (WritesWithin.rawStoreU64 p v hw))
    (fun s a s' h => by cases h; exact ⟨rfl, rfl, rfl⟩)

theorem keyIs_pureM (p : Ptr) (w : CPI.PubkeyWords) : PureM (keyIs p w) := by
  unfold keyIs
  exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ => PureM.pure _

theorem bfail_pureM {α : Type} (e : BunkerError) : PureM (LeanBunker.fail e : SolanaM α) :=
  PureM.fail _

/-- PureM tactic. -/
macro "pm" : tactic => `(tactic| repeat' (first | (with_reducible intro _) | (with_reducible apply PureM.bind) | (with_reducible apply PureM.ite) | (with_reducible apply PureM.dite) | (with_reducible exact PureM.loadU8 _ _) | (with_reducible exact PureM.loadU64 _ _) | (with_reducible exact PureM.rawLoadU8 _) | (with_reducible exact PureM.rawLoadU64 _) | (with_reducible exact PureM.pubkeyEq _ _) | (with_reducible exact PureM.isWritable _) | (with_reducible exact PureM.isSigner _) | (with_reducible exact PureM.dataLen _) | (with_reducible exact PureM.pure _) | (with_reducible exact PureM.fail _) | (with_reducible exact PureM.require _ _) | (with_reducible exact keyIs_pureM _ _) | (with_reducible exact bfail_pureM _) | split | (dsimp only)))

theorem checkVerifier_pureM (a : AccountView) : PureM (checkVerifier a) := by unfold checkVerifier; pm
theorem checkNamedWritable_pureM (a : AccountView) (k : Ptr) :
    PureM (StakeCpi.checkNamedWritable a k) := by unfold StakeCpi.checkNamedWritable; pm
theorem checkClock_pureM (a : AccountView) : PureM (StakeCpi.checkClock a) := by
  unfold StakeCpi.checkClock; pm
theorem checkStakeHistory_pureM (a : AccountView) : PureM (StakeCpi.checkStakeHistory a) := by
  unfold StakeCpi.checkStakeHistory; pm
theorem checkStakeProgram_pureM (a : AccountView) : PureM (StakeCpi.checkStakeProgram a) := by
  unfold StakeCpi.checkStakeProgram; pm
theorem checkSigner_pureM (a : AccountView) : PureM (StakeCpi.checkSigner a) := by
  unfold StakeCpi.checkSigner; pm
theorem decode_pureM (p len : UInt64) : PureM (Action.decode p len) := by
  unfold Action.decode Action.takeOpt; pm

/-- Extra leaves for `frm` (extended by `macro_rules` below as lemmas become available). -/
syntax "frm_leaf" : tactic
macro_rules | `(tactic| frm_leaf) => `(tactic| fail "no leaf")

/-- Frame tactic: walk binds, conditionals and the primitive steps of straight-line code. -/
macro "frm" : tactic => `(tactic| repeat' (first | (with_reducible intro _) | (with_reducible apply Frame.bind0) | (with_reducible apply Frame.ite) | (with_reducible apply Frame.dite) | (with_reducible apply Frame.pure) | (with_reducible apply Frame.fail) | (with_reducible apply Frame.require) | (with_reducible apply Frame.storeU8) | (with_reducible apply Frame.storeU16) | (with_reducible apply Frame.storeU32) | (with_reducible apply Frame.storeU64) | (with_reducible apply Frame.rawStoreU64) | (with_reducible exact Frame.of_pureM _ _ (PureM.loadU8 _ _)) | (with_reducible exact Frame.of_pureM _ _ (PureM.loadU16 _ _)) | (with_reducible exact Frame.of_pureM _ _ (PureM.loadU32 _ _)) | (with_reducible exact Frame.of_pureM _ _ (PureM.loadU64 _ _)) | (with_reducible exact Frame.of_pureM _ _ (PureM.rawLoadU8 _)) | (with_reducible exact Frame.of_pureM _ _ (PureM.rawLoadU64 _)) | (with_reducible exact Frame.of_pureM _ _ (PureM.pubkeyEq _ _)) | (with_reducible exact Frame.of_pureM _ _ (PureM.isWritable _)) | (with_reducible exact Frame.of_pureM _ _ (PureM.isSigner _)) | (with_reducible exact Frame.of_pureM _ _ (PureM.dataLen _)) | (with_reducible exact Frame.of_pureM _ _ (keyIs_pureM _ _)) | (with_reducible exact Frame.of_pureM _ _ (bfail_pureM _)) | (with_reducible exact Frame.of_pureM _ _ (checkVerifier_pureM _)) | (with_reducible exact Frame.of_pureM _ _ (checkNamedWritable_pureM _ _)) | (with_reducible exact Frame.of_pureM _ _ (checkClock_pureM _)) | (with_reducible exact Frame.of_pureM _ _ (checkStakeHistory_pureM _)) | (with_reducible exact Frame.of_pureM _ _ (checkStakeProgram_pureM _)) | (with_reducible exact Frame.of_pureM _ _ (checkSigner_pureM _)) | (with_reducible exact Frame.of_pureM _ _ (decode_pureM _ _)) | frm_leaf | split | (dsimp only)))

/-- Discharge `frm`'s side goals: no-wrap and span inclusion, by arithmetic. -/
macro "frmside" : tactic => `(tactic| all_goals (intros; (try apply Or.inr); (try simp only [inSpan, inSpanNat] at *); (try simp only [UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow, LeanBunker.SIGNER_SEEDS_OFF, LeanBunker.SIGNER_SIGNERS_OFF, LeanBunker.SIGNER_BUF_LEN, LeanBunker.OFF_INITIALIZER, LeanBunker.OFF_BUNKER_ID, LeanBunker.OFF_BUMP] at *); omega))

theorem Frame.writeBunkerSigner {R : UInt64 → Prop} (d : Nat) (buf i b bp : UInt64)
    (hb : buf.toNat + 88 ≤ 2 ^ 64) (hR : ∀ x, inSpan buf 88 x → R x) :
    Frame R d (LeanBunker.writeBunkerSigner buf i b bp) := by
  refine Frame.mono (R1 := inSpan buf 88) ?_ hR (Nat.le_refl _)
  unfold LeanBunker.writeBunkerSigner
  frm
  frmside

theorem Frame.writeMeta {R : UInt64 → Prop} (d : Nat) (p a : UInt64) (w sg : UInt8)
    (hb : p.toNat + 16 ≤ 2 ^ 64) (hR : ∀ x, inSpan p 16 x → R x) :
    Frame R d (CPI.writeMeta p a w sg) := by
  refine Frame.mono (R1 := inSpan p 16) ?_ hR (Nat.le_refl _)
  unfold CPI.writeMeta
  frm
  frmside

theorem Frame.writeAccountInfo {R : UInt64 → Prop} (d : Nat) (p a : UInt64)
    (hb : p.toNat + 56 ≤ 2 ^ 64) (hR : ∀ x, inSpan p 56 x → R x) :
    Frame R d (CPI.writeAccountInfo p a) := by
  refine Frame.mono (R1 := inSpan p 56) ?_ hR (Nat.le_refl _)
  unfold CPI.writeAccountInfo
  frm
  frmside

theorem Frame.writeInstruction {R : UInt64 → Prop} (d : Nat) (p a b c e f : UInt64)
    (hb : p.toNat + 40 ≤ 2 ^ 64) (hR : ∀ x, inSpan p 40 x → R x) :
    Frame R d (CPI.writeInstruction p a b c e f) := by
  refine Frame.mono (R1 := inSpan p 40) ?_ hR (Nat.le_refl _)
  unfold CPI.writeInstruction
  frm
  frmside

theorem Frame.pubkeyCopy {R : UInt64 → Prop} (d : Nat) (p q : UInt64)
    (hb : p.toNat + 32 ≤ 2 ^ 64) (hR : ∀ x, inSpan p 32 x → R x) :
    Frame R d (LeanSVM.pubkeyCopy p q) := by
  refine Frame.mono (R1 := inSpan p 32) ?_ hR (Nat.le_refl _)
  unfold LeanSVM.pubkeyCopy
  frm
  frmside

macro_rules | `(tactic| frm_leaf) => `(tactic| with_reducible apply Frame.writeBunkerSigner)
macro_rules | `(tactic| frm_leaf) => `(tactic| with_reducible apply Frame.writeMeta)
macro_rules | `(tactic| frm_leaf) => `(tactic| with_reducible apply Frame.writeAccountInfo)
macro_rules | `(tactic| frm_leaf) => `(tactic| with_reducible apply Frame.writeInstruction)
macro_rules | `(tactic| frm_leaf) => `(tactic| with_reducible apply Frame.pubkeyCopy)
macro_rules | `(tactic| frm_leaf) => `(tactic| with_reducible apply Frame.createProgramAddress)
macro_rules | `(tactic| frm_leaf) => `(tactic| with_reducible apply Frame.sha256)

theorem Frame.checkBunker (R : UInt64 → Prop) (acc progId : UInt64) :
    Frame R 120 (LeanBunker.checkBunker acc progId) := by
  unfold LeanBunker.checkBunker
  refine Frame.mono (R1 := R) (d1 := (SIGNER_BUF_LEN + 32 : UInt64).toNat + 0) ?_
    (fun _ h => h) (by decide)
  refine Frame.stackAlloc_bind _ (by decide) fun buf hb => ?_
  frm
  frmside

theorem Frame.checkVoting (R : UInt64 → Prop) (acc progId : UInt64) :
    Frame R 120 (Vote.checkVoting acc progId) := by
  unfold Vote.checkVoting
  have := Frame.checkBunker R acc progId
  refine Frame.mono (d1 := 120 + 0) (Frame.bind this fun _ => ?_) (fun _ h => h) (by decide)
  frm

theorem Frame.actionHash (R : UInt64 → Prop) (p len out : UInt64)
    (hw : out.toNat + 32 ≤ 2 ^ 64) (hR : ∀ x, inSpan out 32 x → R x) :
    Frame R 16 (Execute.actionHash p len out) := by
  unfold Execute.actionHash
  refine Frame.stackAlloc_bind (d := 0) 16 (by decide) fun buf hb => ?_
  frm
  all_goals first | exact hw | (exact Or.inl (hR _ (by assumption))) | skip
  frmside

theorem Frame.writeStakeProgramId {R : UInt64 → Prop} (d : Nat) (p : UInt64)
    (hb : p.toNat + 32 ≤ 2 ^ 64) (hR : ∀ x, inSpan p 32 x → R x) :
    Frame R d (StakeCpi.writeStakeProgramId p) := by
  refine Frame.mono (R1 := inSpan p 32) ?_ hR (Nat.le_refl _)
  unfold StakeCpi.writeStakeProgramId
  frm
  frmside

theorem Frame.custodySigner {R : UInt64 → Prop} (d : Nat) (buf bunker : UInt64)
    (hb : buf.toNat + 88 ≤ 2 ^ 64) (hR : ∀ x, inSpan buf 88 x → R x) :
    Frame R d (Execute.custodySigner buf bunker) :=
  Frame.writeBunkerSigner d buf _ _ _ hb hR

theorem Frame.putOptU64 {R : UInt64 → Prop} (d : Nat) (data off : UInt64) (has : Bool) (v : UInt64)
    (hoff : off.toNat + 9 ≤ 56) (hb : data.toNat + 56 ≤ 2 ^ 64)
    (hR : ∀ x, inSpan data 56 x → R x) :
    Frame R d (StakeCpi.putOptU64 data off has v) := by
  refine Frame.mono (R1 := inSpan data 56) ?_ hR (Nat.le_refl _)
  unfold StakeCpi.putOptU64
  frm
  frmside

theorem putOptU64_ret {data off : UInt64} {has : Bool} {v r : UInt64} {s s' : SvmState}
    (hoff : off.toNat + 9 ≤ 56) (h : StakeCpi.putOptU64 data off has v s = .ok r s') :
    r.toNat ≤ off.toNat + 9 := by
  unfold StakeCpi.putOptU64 at h
  cases has
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, pure_ok_iff] at h
    obtain ⟨_, _, _, rfl, _⟩ := h
    simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  · simp only [↓reduceIte, bind_ok_iff, pure_ok_iff] at h
    obtain ⟨_, _, _, _, _, _, rfl, _⟩ := h
    simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega

/-- `bind` keeping a fact `P` about the intermediate result. -/
theorem Frame.bind_spec {α β : Type} {R : UInt64 → Prop} {d : Nat} {m : SolanaM α}
    {f : α → SolanaM β} (P : α → Prop) (hm : Frame R 0 m)
    (hP : ∀ s a s', m s = .ok a s' → P a) (hf : ∀ a, P a → Frame R d (f a)) :
    Frame R d (m >>= f) := by
  intro s b s'' hd hr
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff m f b s s'').mp hr
  obtain ⟨c1, p1, l1, u1, m1⟩ := hm s a s1 (by omega) h1
  obtain ⟨c2, p2, l2, u2, m2⟩ := hf a (hP s a s1 h1) s1 b s'' (by omega) h2
  exact ⟨c2.trans c1, p2.trans p1, Nat.le_trans l2 l1, by omega,
    fun x hx hn => (m2 x (by omega) hn).trans (m1 x hx hn)⟩

theorem FrameH.bind_spec {α β : Type} {H R : UInt64 → Prop} {d : Nat} {m : SolanaM α}
    {f : α → SolanaM β} (P : α → Prop) (hm : FrameH H R 0 m)
    (hP : ∀ s a s', m s = .ok a s' → P a) (hf : ∀ a, P a → FrameH H R d (f a)) :
    FrameH H R d (m >>= f) := by
  intro s b s'' hd hh hr
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff m f b s s'').mp hr
  obtain ⟨c1, p1, l1, u1, m1⟩ := hm s a s1 (by omega) hh h1
  obtain ⟨c2, p2, l2, u2, m2⟩ := hf a (hP s a s1 h1) s1 b s'' (by omega) (by rw [c1]; exact hh) h2
  exact ⟨c2.trans c1, p2.trans p1, Nat.le_trans l2 l1, by omega,
    fun x hx hH hn => (m2 x (by omega) hH hn).trans (m1 x hx hH hn)⟩

macro_rules | `(tactic| frm_leaf) => `(tactic| with_reducible apply Frame.writeStakeProgramId)
macro_rules | `(tactic| frm_leaf) => `(tactic| with_reducible apply Frame.custodySigner)
macro_rules | `(tactic| frm_leaf) => `(tactic| with_reducible apply Frame.putOptU64)

/-- Extra leaves for `frmH`. -/
syntax "frmH_leaf" : tactic
macro_rules | `(tactic| frmH_leaf) => `(tactic| fail "no leaf")

/-- `FrameH` walk: binds and conditionals, CPIs, and CPI-free steps through `frm`. -/
macro "frmH" : tactic => `(tactic| repeat' (first | (with_reducible intro _) | (with_reducible apply FrameH.bind0) | (with_reducible apply FrameH.ite) | (with_reducible apply FrameH.invoke) | frmH_leaf | (with_reducible apply FrameH.of_frame) | (with_reducible apply Frame.bind0) | (with_reducible apply Frame.ite) | (with_reducible apply Frame.dite) | (with_reducible apply Frame.pure) | (with_reducible apply Frame.fail) | (with_reducible apply Frame.require) | (with_reducible apply Frame.storeU8) | (with_reducible apply Frame.storeU16) | (with_reducible apply Frame.storeU32) | (with_reducible apply Frame.storeU64) | (with_reducible apply Frame.rawStoreU64) | (with_reducible exact Frame.of_pureM _ _ (PureM.loadU8 _ _)) | (with_reducible exact Frame.of_pureM _ _ (PureM.loadU64 _ _)) | (with_reducible exact Frame.of_pureM _ _ (PureM.pubkeyEq _ _)) | (with_reducible exact Frame.of_pureM _ _ (keyIs_pureM _ _)) | (with_reducible exact Frame.of_pureM _ _ (bfail_pureM _)) | (with_reducible exact Frame.of_pureM _ _ (checkNamedWritable_pureM _ _)) | (with_reducible exact Frame.of_pureM _ _ (checkClock_pureM _)) | (with_reducible exact Frame.of_pureM _ _ (checkStakeHistory_pureM _)) | (with_reducible exact Frame.of_pureM _ _ (checkStakeProgram_pureM _)) | (with_reducible exact Frame.of_pureM _ _ (checkSigner_pureM _)) | frm_leaf | (dsimp only)))

theorem FrameH.withdraw (H R : UInt64 → Prop) (a b c e f g l sg : UInt64) :
    FrameH H R 520 (StakeCpi.withdraw a b c e f g l sg) := by
  unfold StakeCpi.withdraw
  refine FrameH.mono (R1 := R) (d1 := (520 : UInt64).toNat + 0) ?_ (fun _ h => h) (by decide)
  refine FrameH.stackAlloc_bind 520 (by decide) fun buf hb => ?_
  frmH
  frmside

theorem FrameH.authorizeWithdrawer (H R : UInt64 → Prop) (a b c e k sg : UInt64) :
    FrameH H R 400 (StakeCpi.authorizeWithdrawer a b c e k sg) := by
  unfold StakeCpi.authorizeWithdrawer
  refine FrameH.mono (R1 := R) (d1 := (400 : UInt64).toNat + 0) ?_ (fun _ h => h) (by decide)
  refine FrameH.stackAlloc_bind 400 (by decide) fun buf hb => ?_
  frmH
  frmside

theorem FrameH.setLockup (H R : UInt64 → Prop) (a b : UInt64) (h1 : Bool) (u : UInt64)
    (h2 : Bool) (ep : UInt64) (h3 : Bool) (cu sg : UInt64) :
    FrameH H R 272 (StakeCpi.setLockup a b h1 u h2 ep h3 cu sg) := by
  unfold StakeCpi.setLockup
  refine FrameH.mono (R1 := R) (d1 := (272 : UInt64).toNat + 0) ?_ (fun _ h => h) (by decide)
  refine FrameH.stackAlloc_bind 272 (by decide) fun buf hb => ?_
  have hb' : buf.toNat + 272 ≤ 2 ^ 64 := hb
  have hR : ∀ x, inSpan (buf + 184) 56 x → R x ∨ inSpan buf 272 x := by frmside
  have hd : (buf + 184).toNat + 56 ≤ 2 ^ 64 := by frmside
  refine FrameH.bind0 (FrameH.of_frame (Frame.writeStakeProgramId 0 _ (by frmside) (by frmside)))
    fun _ => ?_
  refine FrameH.bind0 (FrameH.of_frame (Frame.storeU32 _ 0 _ _ _ (by frmside) (by frmside)))
    fun _ => ?_
  refine FrameH.bind_spec (fun o1 : UInt64 => o1.toNat ≤ 13)
    (FrameH.of_frame (Frame.putOptU64 0 _ _ _ _ (by decide) hd hR))
    (fun _ _ _ h => putOptU64_ret (by decide) h) fun o1 ho1 => ?_
  refine FrameH.bind_spec (fun o2 : UInt64 => o2.toNat ≤ 22)
    (FrameH.of_frame (Frame.putOptU64 0 _ _ _ _ (by omega) hd hR))
    (fun _ _ _ h => by have := putOptU64_ret (by omega) h; omega) fun o2 ho2 => ?_
  frmH
  frmside

macro_rules | `(tactic| frmH_leaf) => `(tactic| with_reducible apply FrameH.withdraw)
macro_rules | `(tactic| frmH_leaf) => `(tactic| with_reducible apply FrameH.authorizeWithdrawer)
macro_rules | `(tactic| frmH_leaf) => `(tactic| with_reducible apply FrameH.setLockup)

theorem FrameH.runWithdraw (H R : UInt64 → Prop) (v k t l : UInt64) :
    FrameH H R 608 (Execute.runWithdraw v k t l) := by
  unfold Execute.runWithdraw
  refine FrameH.mono (R1 := R) (d1 := (SIGNER_BUF_LEN : UInt64).toNat + 520) ?_ (fun _ h => h)
    (by decide)
  refine FrameH.stackAlloc_bind _ (by decide) fun buf hb => ?_
  frmH
  frmside

theorem FrameH.runAuthorizeWithdrawer (H R : UInt64 → Prop) (v k t : UInt64) :
    FrameH H R 488 (Execute.runAuthorizeWithdrawer v k t) := by
  unfold Execute.runAuthorizeWithdrawer
  refine FrameH.mono (R1 := R) (d1 := (SIGNER_BUF_LEN : UInt64).toNat + 400) ?_ (fun _ h => h)
    (by decide)
  refine FrameH.stackAlloc_bind _ (by decide) fun buf hb => ?_
  frmH
  frmside

theorem FrameH.runSetLockup (H R : UInt64 → Prop) (v k : UInt64) (h1 : Bool) (u : UInt64)
    (h2 : Bool) (ep : UInt64) (h3 : Bool) (cu : UInt64) :
    FrameH H R 360 (Execute.runSetLockup v k h1 u h2 ep h3 cu) := by
  unfold Execute.runSetLockup
  refine FrameH.mono (R1 := R) (d1 := (SIGNER_BUF_LEN : UInt64).toNat + 272) ?_ (fun _ h => h)
    (by decide)
  refine FrameH.stackAlloc_bind _ (by decide) fun buf hb => ?_
  frmH
  frmside

/-- The stake action's account checks and CPI: depth 608, writes only its own stack buffers
    and, through the CPI, what the handler proposes. -/
theorem FrameH.runStakeAction (H R : UInt64 → Prop) (views : UInt64) (a : LeanBunker.ActionView) :
    FrameH H R 608 (Execute.runStakeAction views a) := by
  unfold Execute.runStakeAction
  refine FrameH.ite _ (FrameH.runWithdraw H R _ _ _ _) (FrameH.ite _ ?_ (FrameH.ite _ ?_ ?_))
  · exact FrameH.mono (FrameH.runAuthorizeWithdrawer H R _ _ _) (fun _ h => h) (by decide)
  · exact FrameH.mono (FrameH.runSetLockup H R _ _ _ _ _ _ _ _) (fun _ h => h) (by decide)
  · exact FrameH.of_frame (Frame.pure R 608 ())

end Frames

end LeanBunker.Proofs
