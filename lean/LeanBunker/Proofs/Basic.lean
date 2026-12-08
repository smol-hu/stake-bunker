/-
  LeanBunker.Proofs.Basic — the vocabulary the handler proofs (layer ②) are stated in, and its
  combinators. Nothing here is about the bunker; everything is about lean-svm's `SolanaM` model.

  **What a CPI is in lean-svm.** `sysInvokeSignedC` decodes a `CpiInvocation` from memory and
  asks the state's `cpiHandler : (mem, inv) ↦ (rc, proposedMem)` for the callee's answer; that is
  the only place the handler is read. On success it also replaces the return data with the answer
  of a second state field, `cpiReturnDataHandler : (mem, inv) ↦ Option (programId, data)`
  (lean-svm d27a8bf). `Handler` here is `cpiHandler` only; `cpiReturnDataHandler` is kept as it is
  in the state. Every theorem here quantifies over ALL handlers (and, being about every state,
  over every `cpiReturnDataHandler`).

  * `HFree m`: `m` makes no CPI. Running it under any handler `h` is the run under the state's own
    handler with `h` installed (both on success and on failure).
  * `DependsOnly P m s`: from `s`, the outcome of `m` (its result or error code AND the whole final
    state, except the handler field itself) is the same under any two handlers that answer every
    invocation satisfying `P` identically. So every CPI `m` can reach from `s` whose answer matters
    satisfies `P`: if `m` reached an invocation outside `P`, a handler answering it with `rc = 1`
    and one answering it with `rc = 0` would differ there (every CPI call site of the bunker checks
    `rc == 0`). With `P = fun _ _ => False` it says the outcome does not depend on the handler at
    all: no CPI is reached. (Both runs use the state's own `cpiReturnDataHandler`; the argument
    needs only `rc`, which is `cpiHandler`'s.)
  * `Frame R d m`: the success-path footprint. Started with at least `d` bytes of stack below the
    stack pointer, a successful run keeps the handler and the caller program id, lowers the stack
    pointer by at most `d`, and changes no byte at or above the entry stack pointer except in `R`.
    Accounts (at `ACC_MEM_LO` and up) and the caller's stack buffers sit above it.
-/
import LeanSVM
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify

namespace LeanBunker.Proofs

/-- A CPI callee model (lean-svm's `cpiHandler` field). -/
abbrev Handler := VerifyCpiHandler

/-- `s` with its CPI handler replaced by `h`. -/
def withH (s : SvmState) (h : Handler) : SvmState := { s with cpiHandler := h }

/-- The step result with the handler of its state replaced by `h`. -/
def stepH {α : Type} (r : SvmStep α) (h : Handler) : SvmStep α :=
  match r with
  | .ok a s => .ok a (withH s h)
  | .err c s => .err c (withH s h)

/-- `m` makes no CPI: its run under any handler `h` is its run under the state's own handler,
    with `h` installed. -/
def HFree {α : Type} (m : SolanaM α) : Prop :=
  ∀ s h, m (withH s h) = stepH (m s) h

/-- `h1` and `h2` give the same answer to every invocation satisfying `P`. -/
def Agree (P : (UInt64 → UInt8) → CpiInvocation → Prop) (h1 h2 : Handler) : Prop :=
  ∀ mem inv, P mem inv → h1 mem inv = h2 mem inv

/-- From `s`, the outcome of `m` (result or error code, and the final state except its handler
    field) is the same under any two handlers that agree on every `P`-invocation. -/
def DependsOnly {α : Type} (P : (UInt64 → UInt8) → CpiInvocation → Prop) (m : SolanaM α)
    (s : SvmState) : Prop :=
  ∀ h1 h2, Agree P h1 h2 →
    stepH (m (withH s h1)) defaultCpiHandler = stepH (m (withH s h2)) defaultCpiHandler

/-- Success-path footprint (see the module doc). -/
def Frame {α : Type} (R : UInt64 → Prop) (d : Nat) (m : SolanaM α) : Prop :=
  ∀ s a s', d ≤ s.stackSp.toNat → m s = .ok a s' →
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + d ∧
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → ¬ R x → s'.mem x = s.mem x

namespace Lib

/-! ### `withH` / `stepH` algebra -/

@[simp] theorem withH_withH (s : SvmState) (a b : Handler) : withH (withH s a) b = withH s b := rfl
@[simp] theorem withH_self (s : SvmState) : withH s s.cpiHandler = s := rfl
@[simp] theorem withH_cpiHandler (s : SvmState) (h : Handler) : (withH s h).cpiHandler = h := rfl
@[simp] theorem withH_mem (s : SvmState) (h : Handler) : (withH s h).mem = s.mem := rfl
@[simp] theorem withH_stackSp (s : SvmState) (h : Handler) : (withH s h).stackSp = s.stackSp := rfl

@[simp] theorem withH_returnData (s : SvmState) (h : Handler) :
    (withH s h).returnData = s.returnData := rfl
@[simp] theorem withH_returnDataProgramId (s : SvmState) (h : Handler) :
    (withH s h).returnDataProgramId = s.returnDataProgramId := rfl

theorem withH_eq_of_withH_eq {t1 t2 : SvmState} {d : Handler} (h : withH t1 d = withH t2 d)
    (X : Handler) : withH t2 X = withH t1 X :=
  calc withH t2 X = withH (withH t2 d) X := rfl
    _ = withH (withH t1 d) X := by rw [h]
    _ = withH t1 X := rfl

theorem readU8_withH (s : SvmState) (h : Handler) (a : UInt64) :
    (withH s h).readU8 a = s.readU8 a := rfl

theorem writeU8_withH (s : SvmState) (h : Handler) (a : UInt64) (v : UInt8) :
    (withH s h).writeU8 a v = withH (s.writeU8 a v) h := rfl

theorem writeU16_withH (s : SvmState) (h : Handler) (a : UInt64) (v : UInt16) :
    (withH s h).writeU16 a v = withH (s.writeU16 a v) h := by
  unfold SvmState.writeU16; rw [writeU8_withH, writeU8_withH]

theorem writeU32_withH (s : SvmState) (h : Handler) (a : UInt64) (v : UInt32) :
    (withH s h).writeU32 a v = withH (s.writeU32 a v) h := by
  unfold SvmState.writeU32; rw [writeU16_withH, writeU16_withH]

theorem writeU64_withH (s : SvmState) (h : Handler) (a : UInt64) (v : UInt64) :
    (withH s h).writeU64 a v = withH (s.writeU64 a v) h := by
  unfold SvmState.writeU64; rw [writeU32_withH, writeU32_withH]

@[simp] theorem stepH_ok {α : Type} (a : α) (s : SvmState) (h : Handler) :
    stepH (.ok a s) h = .ok a (withH s h) := rfl
@[simp] theorem stepH_err {α : Type} (c : UInt64) (s : SvmState) (h : Handler) :
    stepH (.err c s : SvmStep α) h = .err c (withH s h) := rfl
theorem stepH_ite {α : Type} (c : Prop) [Decidable c] (a b : SvmStep α) (h : Handler) :
    stepH (if c then a else b) h = if c then stepH a h else stepH b h := by
  split <;> rfl

theorem readBytes_withH (s : SvmState) (h : Handler) (a : UInt64) (n : Nat) :
    (withH s h).readBytes a n = s.readBytes a n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih => simp only [SvmState.readBytes, ih]; rfl

theorem writeBytes_withH (s : SvmState) (h : Handler) (a : UInt64) (bs : List UInt8) :
    (withH s h).writeBytes a bs = withH (s.writeBytes a bs) h := by
  induction bs generalizing s a with
  | nil => rfl
  | cons b bs ih => exact ih (s.writeU8 a b) (a + 1)

theorem readSliceVec_withH (s : SvmState) (h : Handler) (a : UInt64) (n : Nat) :
    (withH s h).readSliceVec a n = s.readSliceVec a n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih => simp only [SvmState.readSliceVec, ih, readBytes_withH]; rfl

theorem memcmpLoop_withH (s : SvmState) (h : Handler) (a b : UInt64) (n : Nat) (o : UInt64) :
    (withH s h).memcmpLoop a b n o = s.memcmpLoop a b n o := by
  induction n generalizing o with
  | zero => rfl
  | succ k ih => simp only [SvmState.memcmpLoop, ih]; rfl

@[simp] theorem stepH_stepH {α : Type} (r : SvmStep α) (a b : Handler) :
    stepH (stepH r a) b = stepH r b := by
  cases r <;> rfl

/-! ### `HFree` -/

namespace HFree

theorem pure {α : Type} (a : α) : HFree (Pure.pure a : SolanaM α) := fun _ _ => rfl

theorem fail {α : Type} (c : UInt64) : HFree (SolanaM.fail c : SolanaM α) := fun _ _ => rfl

theorem require (b : Bool) (c : UInt64) : HFree (SolanaM.require b c) := by
  intro s h; cases b <;> rfl

theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : HFree m) (hf : ∀ a, HFree (f a)) : HFree (m >>= f) := by
  intro s h
  show SolanaM.bind m f (withH s h) = stepH (SolanaM.bind m f s) h
  unfold SolanaM.bind
  rw [hm s h]
  cases m s with
  | ok a s1 => exact hf a s1 h
  | err c s1 => rfl

theorem ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : HFree t) (he : HFree e) : HFree (if c then t else e) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

theorem dite {α : Type} (c : Prop) [Decidable c] {t : c → SolanaM α} {e : ¬ c → SolanaM α}
    (ht : ∀ hc, HFree (t hc)) (he : ∀ hc, HFree (e hc)) :
    HFree (if hc : c then t hc else e hc) := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte]; exact ht hc
  · simp only [hc, ↓reduceDIte]; exact he hc

theorem rawLoadU8 (p : Ptr) : HFree (LeanSVM.rawLoadU8 p) := fun _ _ => rfl
theorem rawLoadU16 (p : Ptr) : HFree (LeanSVM.rawLoadU16 p) := fun _ _ => rfl
theorem rawLoadU32 (p : Ptr) : HFree (LeanSVM.rawLoadU32 p) := fun _ _ => rfl
theorem rawLoadU64 (p : Ptr) : HFree (LeanSVM.rawLoadU64 p) := fun _ _ => rfl
theorem rawStoreU8 (p : Ptr) (v : UInt8) : HFree (LeanSVM.rawStoreU8 p v) := fun _ _ => rfl
theorem rawStoreU16 (p : Ptr) (v : UInt16) : HFree (LeanSVM.rawStoreU16 p v) := by
  intro s h; show SvmStep.ok () _ = SvmStep.ok () _; rw [writeU16_withH]
theorem rawStoreU32 (p : Ptr) (v : UInt32) : HFree (LeanSVM.rawStoreU32 p v) := by
  intro s h; show SvmStep.ok () _ = SvmStep.ok () _; rw [writeU32_withH]
theorem rawStoreU64 (p v : UInt64) : HFree (LeanSVM.rawStoreU64 p v) := by
  intro s h; show SvmStep.ok () _ = SvmStep.ok () _; rw [writeU64_withH]
theorem rawStackAlloc (n : UInt64) : HFree (LeanSVM.rawStackAlloc n) := fun _ _ => rfl
theorem loadU8 (p o : UInt64) : HFree (LeanSVM.loadU8 p o) := fun _ _ => rfl
theorem loadU16 (p o : UInt64) : HFree (LeanSVM.loadU16 p o) := fun _ _ => rfl
theorem loadU32 (p o : UInt64) : HFree (LeanSVM.loadU32 p o) := fun _ _ => rfl
theorem loadU64 (p o : UInt64) : HFree (LeanSVM.loadU64 p o) := fun _ _ => rfl
theorem storeU8 (p o : UInt64) (v : UInt8) : HFree (LeanSVM.storeU8 p o v) := fun _ _ => rfl
theorem storeU16 (p o : UInt64) (v : UInt16) : HFree (LeanSVM.storeU16 p o v) :=
  rawStoreU16 (p + o) v
theorem storeU32 (p o : UInt64) (v : UInt32) : HFree (LeanSVM.storeU32 p o v) :=
  rawStoreU32 (p + o) v
theorem storeU64 (p o v : UInt64) : HFree (LeanSVM.storeU64 p o v) := rawStoreU64 (p + o) v
theorem stackAlloc (n : UInt64) : HFree (LeanSVM.stackAlloc n) := fun _ _ => rfl

theorem sysMemcpy (dst src len : UInt64) : HFree (LeanSVM.sysMemcpy dst src len) := by
  intro s h
  unfold LeanSVM.sysMemcpy
  split
  · rfl
  · show SvmStep.ok () _ = SvmStep.ok () _
    congr 1
    suffices ∀ (n : Nat) (st : SvmState),
        sysMemcpy.loop dst src len n (withH st h) = withH (sysMemcpy.loop dst src len n st) h from
      this _ _
    intro n
    induction n with
    | zero => intro st; rfl
    | succ k ih =>
      intro st; simp only [sysMemcpy.loop]; rw [readU8_withH, writeU8_withH]; exact ih _

theorem memcpy (dst src len : UInt64) : HFree (LeanSVM.memcpy dst src len) := sysMemcpy dst src len

theorem sysMemcmp (a b len r : UInt64) : HFree (LeanSVM.sysMemcmp a b len r) := by
  intro s h; unfold LeanSVM.sysMemcmp; rw [memcmpLoop_withH]
  simp only [writeU32_withH, stepH_ite, stepH_ok, stepH_err]

theorem sha256 (v n r : UInt64) : HFree (LeanSVM.sha256 v n r) := by
  intro s h; unfold LeanSVM.sha256 sysSha256
  simp only [readSliceVec_withH, writeBytes_withH, stepH_ite, stepH_ok, stepH_err]

theorem createProgramAddress (a b c d : UInt64) :
    HFree (LeanSVM.createProgramAddress a b c d) := by
  intro s h
  unfold LeanSVM.createProgramAddress sysCreateProgramAddress
  simp only [withH_mem, readBytes_withH, writeBytes_withH, stepH_ite, stepH_ok]
  split
  · rfl
  · cases decodeSignerSeedGroup s.mem a b.toNat with
    | none => rfl
    | some sb => dsimp only; simp only [stepH_ite, stepH_ok, stepH_err]

theorem getReturnData (a b c : UInt64) : HFree (LeanSVM.getReturnData a b c) := by
  intro s h; unfold LeanSVM.getReturnData sysGetReturnData
  simp only [withH_returnData, withH_returnDataProgramId, writeBytes_withH, stepH_ite,
    stepH_ok, stepH_err]
  rfl

theorem pubkeyEq (p q : Ptr) : HFree (LeanSVM.pubkeyEq p q) := by
  unfold LeanSVM.pubkeyEq
  refine bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ => ite _ (pure _) ?_
  refine bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ => ite _ (pure _) ?_
  refine bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ => ite _ (pure _) ?_
  exact bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem pubkeyCopy (p q : Ptr) : HFree (LeanSVM.pubkeyCopy p q) := by
  unfold LeanSVM.pubkeyCopy
  exact bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => rawStoreU64 _ _

end HFree

/-- Discharge `HFree` goals for straight-line `do` code over the primitives above (and over any
    `HFree` lemma in the local context). -/
macro "hfree" : tactic => `(tactic| repeat' (first | assumption | (intro _) | apply HFree.ite | apply HFree.dite | apply HFree.bind | apply HFree.pure | apply HFree.fail | apply HFree.require | apply HFree.loadU8 | apply HFree.loadU16 | apply HFree.loadU32 | apply HFree.loadU64 | apply HFree.storeU8 | apply HFree.storeU16 | apply HFree.storeU32 | apply HFree.storeU64 | apply HFree.rawLoadU8 | apply HFree.rawLoadU16 | apply HFree.rawLoadU32 | apply HFree.rawLoadU64 | apply HFree.rawStoreU8 | apply HFree.rawStoreU16 | apply HFree.rawStoreU32 | apply HFree.rawStoreU64 | apply HFree.stackAlloc | apply HFree.memcpy | apply HFree.sysMemcmp | apply HFree.sha256 | apply HFree.createProgramAddress | apply HFree.getReturnData | apply HFree.pubkeyEq | apply HFree.pubkeyCopy))

/-! ### `DependsOnly` -/

namespace DependsOnly

variable {P : (UInt64 → UInt8) → CpiInvocation → Prop}

theorem withH_iff {α : Type} {m : SolanaM α} {s : SvmState} (h : Handler) :
    DependsOnly P m (withH s h) ↔ DependsOnly P m s := Iff.rfl

theorem of_hfree {α : Type} {m : SolanaM α} (hm : HFree m) (s : SvmState) :
    DependsOnly P m s := by
  intro h1 h2 _
  rw [hm s h1, hm s h2, stepH_stepH, stepH_stepH]

theorem mono {α : Type} {Q : (UInt64 → UInt8) → CpiInvocation → Prop} {m : SolanaM α}
    {s : SvmState} (hPQ : ∀ mem inv, P mem inv → Q mem inv) (h : DependsOnly P m s) :
    DependsOnly Q m s :=
  fun h1 h2 hag => h h1 h2 (fun mem inv hp => hag mem inv (hPQ mem inv hp))

/-- Sequencing: `m` first, then `f` from every state `m` can succeed into (under any handler; the
    handler `m` leaves must be the one it started with). -/
theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s : SvmState}
    (hm : DependsOnly P m s)
    (hkeep : ∀ h a s1, m (withH s h) = .ok a s1 → s1.cpiHandler = h)
    (hf : ∀ h a s1, m (withH s h) = .ok a s1 → DependsOnly P (f a) s1) :
    DependsOnly P (m >>= f) s := by
  intro h1 h2 hag
  have e := hm h1 h2 hag
  show stepH (SolanaM.bind m f (withH s h1)) _ = stepH (SolanaM.bind m f (withH s h2)) _
  unfold SolanaM.bind
  cases r1 : m (withH s h1) with
  | ok a1 t1 =>
    cases r2 : m (withH s h2) with
    | ok a2 t2 =>
      rw [r1, r2] at e
      simp only [stepH, SvmStep.ok.injEq] at e
      obtain ⟨rfl, et⟩ := e
      have k1 := hkeep h1 a1 t1 r1
      have k2 := hkeep h2 a1 t2 r2
      have ht2 : t2 = withH t1 h2 := by
        have := withH_eq_of_withH_eq et t2.cpiHandler; rw [withH_self, k2] at this; exact this
      have ht1 : t1 = withH t1 h1 := by rw [← k1, withH_self]
      have := hf h1 a1 t1 r1 h1 h2 hag
      rw [← ht1, ← ht2] at this
      exact this
    | err c2 t2 => rw [r1, r2] at e; cases e
  | err c1 t1 =>
    cases r2 : m (withH s h2) with
    | ok a2 t2 => rw [r1, r2] at e; cases e
    | err c2 t2 =>
      rw [r1, r2] at e
      simp only [stepH, SvmStep.err.injEq] at e ⊢
      exact e

/-- Sequencing after CPI-free code. -/
theorem bind_free {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s : SvmState}
    (hm : HFree m) (hf : ∀ a s1, m s = .ok a s1 → DependsOnly P (f a) s1) :
    DependsOnly P (m >>= f) s := by
  refine bind (of_hfree hm s) ?_ ?_
  · intro h a s1 hr
    rw [hm s h] at hr
    cases r : m s with
    | ok a' t => rw [r] at hr; cases hr; rfl
    | err c t => rw [r] at hr; cases hr
  · intro h a s1 hr
    rw [hm s h] at hr
    cases r : m s with
    | ok a' t =>
      rw [r] at hr
      simp only [stepH, SvmStep.ok.injEq] at hr
      obtain ⟨h1, h2⟩ := hr
      subst h1 h2
      exact (withH_iff h).mpr (hf _ _ r)
    | err c t => rw [r] at hr; cases hr

/-- `sysInvokeSignedC` keeps the handler it was called with. -/
theorem invoke_keeps (ix ip il sp sl : UInt64) (s t : SvmState) (rc : UInt64)
    (hr : sysInvokeSignedC ix ip il sp sl s = .ok rc t) : t.cpiHandler = s.cpiHandler := by
  have := sysInvokeSignedC_swap_handler ix ip il sp sl s t rc s.cpiHandler rfl hr
  change sysInvokeSignedC ix ip il sp sl s = _ at this
  rw [hr] at this
  simp only [SvmStep.ok.injEq] at this
  rw [this.2]

theorem invoke_ok (ix ip il sp sl : UInt64) (s : SvmState) :
    ∃ rc t, sysInvokeSignedC ix ip il sp sl s = .ok rc t := by
  cases hr : sysInvokeSignedC ix ip il sp sl s with
  | ok rc t => exact ⟨rc, t, rfl⟩
  | err c t =>
    exfalso
    unfold sysInvokeSignedC at hr
    repeat' (first | (split at hr) | (dsimp only at hr))
    all_goals cases hr

/-- One CPI whose decoded invocation (in the state it is made from) satisfies `P`. -/
theorem invoke {ix ip il sp sl : UInt64} {s : SvmState}
    (hP : P s.mem (decodeCpiInvocation s.mem ix ip il sp sl s.callerProgramId
      s.txDataAllocated)) :
    DependsOnly P (sysInvokeSignedC ix ip il sp sl) s := by
  intro h1 h2 hag
  obtain ⟨rc, t, hr⟩ := invoke_ok ix ip il sp sl (withH s h1)
  have hsw := sysInvokeSignedC_swap_handler ix ip il sp sl (withH s h1) t rc h2
    (hag _ _ hP) hr
  change sysInvokeSignedC ix ip il sp sl (withH s h2) = .ok rc (withH t h2) at hsw
  rw [hr, hsw]
  rfl

end DependsOnly

/-! ### `Frame` -/

namespace Frame

theorem mono {α : Type} {R1 R2 : UInt64 → Prop} {d1 d2 : Nat} {m : SolanaM α}
    (h : Frame R1 d1 m) (hR : ∀ x, R1 x → R2 x) (hd : d1 ≤ d2) : Frame R2 d2 m := by
  intro s a s' hd2 hr
  obtain ⟨h1, h2, h3, h4, h5⟩ := h s a s' (Nat.le_trans hd hd2) hr
  exact ⟨h1, h2, h3, by omega, fun x hx hn => h5 x hx (fun r => hn (hR x r))⟩

theorem of_pureM {α : Type} (R : UInt64 → Prop) (d : Nat) {m : SolanaM α} (hp : PureM m) :
    Frame R d m := by
  intro s a s' _ hr
  have := hp s a s' hr; subst this
  exact ⟨rfl, rfl, Nat.le_refl _, by omega, fun _ _ _ => rfl⟩

theorem bind {α β : Type} {R : UInt64 → Prop} {d1 d2 : Nat} {m : SolanaM α}
    {f : α → SolanaM β} (hm : Frame R d1 m) (hf : ∀ a, Frame R d2 (f a)) :
    Frame R (d1 + d2) (m >>= f) := by
  intro s b s'' hd hr
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff m f b s s'').mp hr
  obtain ⟨c1, p1, l1, u1, m1⟩ := hm s a s1 (by omega) h1
  obtain ⟨c2, p2, l2, u2, m2⟩ := hf a s1 b s'' (by omega) h2
  exact ⟨c2.trans c1, p2.trans p1, Nat.le_trans l2 l1, by omega,
    fun x hx hn => (m2 x (by omega) hn).trans (m1 x hx hn)⟩

/-- `stackAlloc n` (a multiple of 8) then `f buf`, where `f` may also write `[buf, buf + n)`. -/
theorem stackAlloc_bind {β : Type} {R : UInt64 → Prop} {d : Nat} (n : UInt64)
    (h8 : (n + 7) &&& 0xFFFFFFFFFFFFFFF8 = n) {f : Ptr → SolanaM β}
    (hf : ∀ buf, buf.toNat + n.toNat ≤ 2 ^ 64 →
      Frame (fun x => R x ∨ inSpan buf n x) d (f buf)) :
    Frame R (n.toNat + d) (LeanSVM.stackAlloc n >>= f) := by
  intro s b s'' hd hr
  obtain ⟨buf, s1, h1, h2⟩ := (bind_ok_iff _ f b s s'').mp hr
  obtain ⟨hbuf, rfl⟩ := (stackAlloc_ok_iff n buf s s1).mp h1
  rw [h8] at hbuf
  have hlt := s.stackSp.toNat_lt
  have hb : buf.toNat = s.stackSp.toNat - n.toNat := by
    rw [hbuf, UInt64.toNat_sub_of_le]; exact UInt64.le_iff_toNat_le.mpr (by omega)
  obtain ⟨c2, p2, l2, u2, m2⟩ := hf buf (by omega) _ b s'' (by simp only; omega) h2
  simp only at c2 p2 l2 u2 m2
  refine ⟨c2, p2, by omega, by omega, fun x hx hn => ?_⟩
  refine m2 x (by omega) ?_
  rintro (hR | hS)
  · exact hn hR
  · unfold inSpan at hS; omega

theorem ite {α : Type} {R : UInt64 → Prop} {d : Nat} (c : Prop) [Decidable c]
    {t e : SolanaM α} (ht : Frame R d t) (he : Frame R d e) :
    Frame R d (if c then t else e) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

theorem dite {α : Type} {R : UInt64 → Prop} {d : Nat} (c : Prop) [Decidable c]
    {t : c → SolanaM α} {e : ¬ c → SolanaM α}
    (ht : ∀ hc, Frame R d (t hc)) (he : ∀ hc, Frame R d (e hc)) :
    Frame R d (if hc : c then t hc else e hc) := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte]; exact ht hc
  · simp only [hc, ↓reduceDIte]; exact he hc

theorem pure {α : Type} (R : UInt64 → Prop) (d : Nat) (a : α) :
    Frame R d (Pure.pure a : SolanaM α) := of_pureM R d (PureM.pure a)

theorem fail {α : Type} (R : UInt64 → Prop) (d : Nat) (c : UInt64) :
    Frame R d (SolanaM.fail c : SolanaM α) := of_pureM R d (PureM.fail c)

theorem require (R : UInt64 → Prop) (d : Nat) (b : Bool) (c : UInt64) :
    Frame R d (SolanaM.require b c) := of_pureM R d (PureM.require b c)

/-- A memory-only primitive: `WritesWithin R m` and `m` changes no other field. -/
theorem of_writesWithin {α : Type} {R : UInt64 → Prop} (d : Nat) {m : SolanaM α}
    (hw : WritesWithin R m)
    (hk : ∀ s a s', m s = .ok a s' →
      s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
      s'.stackSp = s.stackSp) :
    Frame R d m := by
  intro s a s' _ hr
  obtain ⟨c, p, sp⟩ := hk s a s' hr
  exact ⟨c, p, by rw [sp]; omega, by rw [sp]; omega, fun x _ hn => hw s a s' hr x hn⟩

theorem storeU8 (R : UInt64 → Prop) (d : Nat) (p o : UInt64) (v : UInt8)
    (hR : ∀ x, inSpan (p + o) 1 x → R x) : Frame R d (LeanSVM.storeU8 p o v) :=
  of_writesWithin d (WritesWithin.weaken hR (WritesWithin.storeU8 p o v))
    (fun s a s' h => by cases h; exact ⟨rfl, rfl, rfl⟩)

theorem storeU16 (R : UInt64 → Prop) (d : Nat) (p o : UInt64) (v : UInt16)
    (hw : (p + o).toNat + 2 ≤ 2 ^ 64)
    (hR : ∀ x, inSpan (p + o) 2 x → R x) : Frame R d (LeanSVM.storeU16 p o v) :=
  of_writesWithin d (WritesWithin.weaken hR (WritesWithin.storeU16 p o v hw))
    (fun s a s' h => by cases h; exact ⟨rfl, rfl, rfl⟩)

theorem storeU32 (R : UInt64 → Prop) (d : Nat) (p o : UInt64) (v : UInt32)
    (hw : (p + o).toNat + 4 ≤ 2 ^ 64)
    (hR : ∀ x, inSpan (p + o) 4 x → R x) : Frame R d (LeanSVM.storeU32 p o v) :=
  of_writesWithin d (WritesWithin.weaken hR (WritesWithin.storeU32 p o v hw))
    (fun s a s' h => by cases h; exact ⟨rfl, rfl, rfl⟩)

theorem storeU64 (R : UInt64 → Prop) (d : Nat) (p o v : UInt64)
    (hw : (p + o).toNat + 8 ≤ 2 ^ 64)
    (hR : ∀ x, inSpan (p + o) 8 x → R x) : Frame R d (LeanSVM.storeU64 p o v) :=
  of_writesWithin d (WritesWithin.weaken hR (WritesWithin.storeU64 p o v hw))
    (fun s a s' h => by cases h; exact ⟨rfl, rfl, rfl⟩)

end Frame

/-! ### `MemAbove`: no byte at or above `lo` changed -/

/-- Every byte at or above `lo` is the same in `s'` as in `s`. -/
def MemAbove (lo : Nat) (s s' : SvmState) : Prop := ∀ x : UInt64, lo ≤ x.toNat → s'.mem x = s.mem x

namespace MemAbove

theorem refl (lo : Nat) (s : SvmState) : MemAbove lo s s := fun _ _ => rfl

theorem of_mem_eq {lo : Nat} {s s' : SvmState} (h : s'.mem = s.mem) : MemAbove lo s s' :=
  fun x _ => by rw [h]

theorem trans {lo : Nat} {s1 s2 s3 : SvmState} (h1 : MemAbove lo s1 s2) (h2 : MemAbove lo s2 s3) :
    MemAbove lo s1 s3 := fun x hx => (h2 x hx).trans (h1 x hx)

theorem mono {lo lo' : Nat} {s s' : SvmState} (h : MemAbove lo s s') (hl : lo ≤ lo') :
    MemAbove lo' s s' := fun x hx => h x (Nat.le_trans hl hx)

theorem writeU8 {lo : Nat} (s : SvmState) (a : UInt64) (v : UInt8) (h : a.toNat < lo) :
    MemAbove lo s (s.writeU8 a v) := fun x hx =>
  mem_writeU8_ne s a x v (fun e => by subst e; omega)

theorem writeU16 {lo : Nat} (s : SvmState) (a : UInt64) (v : UInt16) (h : a.toNat + 2 ≤ lo) :
    MemAbove lo s (s.writeU16 a v) := fun x hx => by
  have := x.toNat_lt; exact mem_writeU16_outside s a x v (by omega) (fun hs => by unfold inSpan at hs; simp at hs; omega)

theorem writeU32 {lo : Nat} (s : SvmState) (a : UInt64) (v : UInt32) (h : a.toNat + 4 ≤ lo) :
    MemAbove lo s (s.writeU32 a v) := fun x hx => by
  have := x.toNat_lt; exact mem_writeU32_outside s a x v (by omega) (fun hs => by unfold inSpan at hs; simp at hs; omega)

theorem writeU64 {lo : Nat} (s : SvmState) (a v : UInt64) (h : a.toNat + 8 ≤ lo) :
    MemAbove lo s (s.writeU64 a v) := fun x hx => by
  have := x.toNat_lt; exact mem_writeU64_outside_span s a x v (by omega) (fun hs => by unfold inSpan at hs; simp at hs; omega)

theorem writeBytes {lo : Nat} (s : SvmState) (a : UInt64) (bs : List UInt8)
    (h : a.toNat + bs.length ≤ lo) : MemAbove lo s (s.writeBytes a bs) := fun x hx => by
  have := x.toNat_lt; exact SvmState.writeBytes_mem_outside s a bs x (by omega) (by omega)

theorem memcpy {lo : Nat} {dst src len : UInt64} {s s' : SvmState}
    (hr : LeanSVM.memcpy dst src len s = .ok () s') (h : dst.toNat + len.toNat ≤ lo)
    (hw : dst.toNat + len.toNat ≤ 2 ^ 64) :
    MemAbove lo s s' := by
  unfold LeanSVM.memcpy sysMemcpy at hr
  split at hr
  · cases hr
  · simp only [SvmStep.ok.injEq, true_and] at hr
    subst hr
    suffices ∀ (n : Nat) (st : SvmState), n ≤ len.toNat →
        MemAbove lo st (sysMemcpy.loop dst src len n st) from this _ _ (Nat.le_refl _)
    intro n
    induction n with
    | zero => intro st _; exact refl lo st
    | succ k ih =>
      intro st hk
      simp only [sysMemcpy.loop]
      refine trans (writeU8 st _ _ ?_) (ih _ (by omega))
      have hlt : len.toNat - (k + 1) < 2 ^ 64 := by have := len.toNat_lt; omega
      have ho : (len.toNat - (k + 1)).toUInt64.toNat = len.toNat - (k + 1) := by
        simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hlt
      have := dst.toNat_lt
      rw [u64_add_toNat_noWrap (by rw [ho]; omega), ho]
      omega

theorem readU8 {lo : Nat} {s s' : SvmState} (h : MemAbove lo s s') {p : UInt64}
    (hp : lo ≤ p.toNat) : s'.readU8 p = s.readU8 p := h p hp

theorem readU64 {lo : Nat} {s s' : SvmState} (h : MemAbove lo s s') {p : UInt64}
    (hp : lo ≤ p.toNat) (hw : p.toNat + 8 ≤ 2 ^ 64) : s'.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange hw (fun x hx => h x (by unfold inSpan at hx; omega))

theorem readPubkey {lo : Nat} {s s' : SvmState} (h : MemAbove lo s s') {p : UInt64}
    (hp : lo ≤ p.toNat) (hw : p.toNat + 32 ≤ 2 ^ 64) : readPubkey s' p = readPubkey s p :=
  readPubkey_eq_of_memEqRange hw (fun x hx => h x (by unfold inSpan at hx; omega))

/-- A `Frame R d` run changes nothing at or above `lo ≥ sp` outside `R`. -/
theorem of_frame {α : Type} {R : UInt64 → Prop} {d : Nat} {m : SolanaM α} (hm : Frame R d m)
    {s s' : SvmState} {a : α} (hr : m s = .ok a s') (hd : d ≤ s.stackSp.toNat) {lo : Nat}
    (hlo : s.stackSp.toNat ≤ lo) (hR : ∀ x : UInt64, lo ≤ x.toNat → ¬ R x) :
    MemAbove lo s s' := fun x hx =>
  (hm s a s' hd hr).2.2.2.2 x (by omega) (hR x hx)

end MemAbove

end Lib

end LeanBunker.Proofs
