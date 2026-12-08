/-
  LeanBunker.Proofs.CpiRequest — the request side of the verifier CPIs: `cpiVerify` and
  `cpiPrepare` split, by a proved equation, into the code before the CPI (`cpiVerifyPre`,
  `cpiPreparePre`, verbatim copies) and the code from the CPI on. A successful `…Pre` run fixes
  the state the CPI is made from; this module proves what it holds: the instruction words and,
  when the inputs lie at or above the stack pointer, the exact instruction data bytes.
-/
import LeanBunker.Proofs.VerifierPin

open LeanSVM LeanSVM.Verify

namespace LeanBunker.Proofs

open Lib

namespace VerdictOrigin

open VerifierPin

/-! #### The fields a CPI decodes with or answers from, other than memory -/

/-- `s'` has the return-data handler, caller program id and transaction allocation of `s`. -/
def Keeps (s s' : SvmState) : Prop :=
  s'.cpiReturnDataHandler = s.cpiReturnDataHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    s'.txDataAllocated = s.txDataAllocated

theorem Keeps.trans {s1 s2 s3 : SvmState} (h1 : Keeps s1 s2) (h2 : Keeps s2 s3) : Keeps s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem Keeps.writeU8 (s : SvmState) (a : UInt64) (v : UInt8) : Keeps s (s.writeU8 a v) :=
  ⟨rfl, rfl, rfl⟩

theorem Keeps.memcpy {dst src len : UInt64} {s s' : SvmState}
    (hr : LeanSVM.memcpy dst src len s = .ok () s') : Keeps s s' := by
  unfold LeanSVM.memcpy sysMemcpy at hr
  split at hr
  · cases hr
  · simp only [SvmStep.ok.injEq, true_and] at hr
    subst hr
    suffices ∀ (n : Nat) (st : SvmState), Keeps st (sysMemcpy.loop dst src len n st) from
      this _ _
    intro n
    induction n with
    | zero => intro st; exact ⟨rfl, rfl, rfl⟩
    | succ k ih =>
      intro st; simp only [sysMemcpy.loop]; exact (Keeps.writeU8 _ _ _).trans (ih _)

theorem Keeps.writeInstruction {a b c d e f : UInt64} {s s' : SvmState}
    (h : CPI.writeInstruction a b c d e f s = .ok () s') : Keeps s s' := by
  unfold CPI.writeInstruction storeU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind] at h; cases h; exact ⟨rfl, rfl, rfl⟩

/-! #### Four words back to 32 bytes -/

theorem memReadBytes_bytesMem (bs : List UInt8) :
    ∀ (n k : Nat), k + n ≤ bs.length → bs.length < 2 ^ 64 →
      memReadBytes (bytesMem bs) (UInt64.ofNat k) n = (bs.drop k).take n
  | 0, _, _, _ => by simp [memReadBytes]
  | n + 1, k, hk, hl => by
    have e : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat]
      omega
    rw [memReadBytes, e, memReadBytes_bytesMem bs n (k + 1) (by omega) hl,
      List.drop_eq_getElem_cons (by omega : k < bs.length), List.take_succ_cons]
    have hk' : (UInt64.ofNat k).toNat = k := by
      simp only [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    simp [bytesMem, hk', List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : k < bs.length)]

/-- A 32-byte list read as four little-endian words (`wordsLE`, how `keyIs` reads a key) and
    written back as bytes is the list itself. -/
theorem pubkeyToBytes_wordsLE (bs : List UInt8) (h : bs.length = 32) :
    pubkeyToBytes (wordsLE bs) = bs := by
  unfold wordsLE
  rw [← memReadBytes_32_eq_pubkeyToBytes_mem, show (0 : UInt64) = UInt64.ofNat 0 from rfl,
    memReadBytes_bytesMem bs 32 0 (by omega) (by omega)]
  simp [List.take_of_length_le (by omega : bs.length ≤ 32)]

/-! #### Byte copies -/

/-- `(a + i).toNat` without wrap, for a `Nat` offset `i`. -/
theorem addN_toNat (a : UInt64) (i : Nat) (h : a.toNat + i < 2 ^ 64) :
    (a + UInt64.ofNat i).toNat = a.toNat + i := by
  have hi : (UInt64.ofNat i).toNat = i := by
    simp only [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [toNat_add (by rw [hi]; exact h), hi]

theorem mem_congr_toNat (m : UInt64 → UInt8) {x y : UInt64} (h : x.toNat = y.toNat) :
    m x = m y := by rw [UInt64.toNat_inj.mp h]

/-- No byte outside `[lo, hi)` changed. -/
def MemOutside (lo hi : Nat) (s s' : SvmState) : Prop :=
  ∀ x : UInt64, (x.toNat < lo ∨ hi ≤ x.toNat) → s'.mem x = s.mem x

/-- `memcpy` from a source above its destination: byte `i` of the destination is byte `i` of
    the source, and nothing outside the destination changes. -/
theorem memcpy_spec {dst src len : UInt64} {st st' : SvmState}
    (hr : LeanSVM.memcpy dst src len st = .ok () st')
    (hd : dst.toNat + len.toNat ≤ src.toNat) (hs : src.toNat + len.toNat ≤ 2 ^ 64) :
    (∀ i, i < len.toNat → st'.mem (dst + UInt64.ofNat i) = st.mem (src + UInt64.ofNat i)) ∧
    MemOutside dst.toNat (dst.toNat + len.toNat) st st' := by
  unfold LeanSVM.memcpy sysMemcpy at hr
  split at hr
  · cases hr
  · simp only [SvmStep.ok.injEq, true_and] at hr
    subst hr
    suffices H : ∀ (n : Nat) (st1 : SvmState), n ≤ len.toNat →
        (∀ i, i < len.toNat - n →
          st1.mem (dst + UInt64.ofNat i) = st.mem (src + UInt64.ofNat i)) →
        MemOutside dst.toNat (dst.toNat + (len.toNat - n)) st st1 →
        (∀ i, i < len.toNat → (sysMemcpy.loop dst src len n st1).mem (dst + UInt64.ofNat i) =
          st.mem (src + UInt64.ofNat i)) ∧
        MemOutside dst.toNat (dst.toNat + len.toNat) st (sysMemcpy.loop dst src len n st1) from
      H len.toNat st (Nat.le_refl _) (fun i hi => absurd hi (by omega)) (fun _ _ => rfl)
    intro n
    induction n with
    | zero =>
      intro st1 _ ha hb
      simp only [Nat.sub_zero] at ha hb
      exact ⟨ha, hb⟩
    | succ n ih =>
      intro st1 hn ha hb
      simp only [sysMemcpy.loop, Nat.toUInt64]
      have hk : (dst + UInt64.ofNat (len.toNat - (n + 1))).toNat =
          dst.toNat + (len.toNat - (n + 1)) := addN_toNat _ _ (by omega)
      have hsk : (src + UInt64.ofNat (len.toNat - (n + 1))).toNat =
          src.toNat + (len.toNat - (n + 1)) := addN_toNat _ _ (by omega)
      apply ih _ (by omega)
      · intro i hi
        have hik : (dst + UInt64.ofNat i).toNat = dst.toNat + i := addN_toNat _ _ (by omega)
        by_cases he : i = len.toNat - (n + 1)
        · rw [he, mem_writeU8_same]
          exact hb _ (Or.inr (by rw [hsk]; omega))
        · rw [mem_writeU8_ne _ _ _ _ (fun e => by rw [e] at hik; omega)]
          exact ha i (by omega)
      · intro x hx
        rw [mem_writeU8_ne _ _ _ _ (fun e => by rw [e] at hx; omega)]
        exact hb x (by omega)

theorem ofNat_succ_add (a : UInt64) (i : Nat) :
    a + UInt64.ofNat (i + 1) = a + 1 + UInt64.ofNat i := by
  rw [u64_add_assoc]; congr 1
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat]
  omega

theorem cons_congr {a b : UInt8} {l l' : List UInt8} (h1 : a = b) (h2 : l = l') :
    a :: l = b :: l' := by rw [h1, h2]

theorem append_congr {a b c d : List UInt8} (h1 : a = b) (h2 : c = d) : a ++ c = b ++ d := by
  rw [h1, h2]

/-- Two byte maps that agree byte for byte on two ranges read the same bytes there. -/
theorem memReadBytes_congr (m1 m2 : UInt64 → UInt8) :
    ∀ (n : Nat) (a b : UInt64), (∀ i, i < n → m1 (a + UInt64.ofNat i) = m2 (b + UInt64.ofNat i)) →
      memReadBytes m1 a n = memReadBytes m2 b n
  | 0, _, _, _ => rfl
  | n + 1, a, b, h => by
    have h0 := h 0 (by omega)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, u64_add_0] at h0
    simp only [memReadBytes]
    rw [h0, memReadBytes_congr m1 m2 n (a + 1) (b + 1) (fun i hi => by
      have := h (i + 1) (by omega); rwa [ofNat_succ_add, ofNat_succ_add] at this)]

end VerdictOrigin

/-! #### `cpiVerify` / `cpiPrepare` split at their CPI -/

/-- `cpiVerify` (`Verifier.lean`) up to its CPI, statement for statement; returns the
    instruction buffer `buf`. -/
def cpiVerifyPre (verifier : AccountView) (pk sig msg : Ptr) (msgLen : UInt64) :
    SolanaM Ptr := do
  let buf ← stackAlloc 1896
  SolanaM.require (msgLen <= MAX_VERIFY_MSG) Err.invalidArgument
  let data := buf + 40
  storeU8 data 0 1
  memcpy (data + 1) pk 1024
  memcpy (data + 1025) sig 666
  memcpy (data + 1691) msg msgLen
  CPI.writeInstruction buf (AccountView.keyPtr verifier) buf 0 data (1691 + msgLen)
  return buf

/-- `cpiVerify` from its CPI on, statement for statement. -/
def cpiVerifyPost (buf : Ptr) : SolanaM Bool := do
  let pid := buf + 1856
  let verdict := buf + 1888
  let rc ← sysInvokeSignedC buf 0 0 0 0
  SolanaM.require (rc == 0) rc
  let n ← getReturnData verdict 1 pid
  SolanaM.require (n == 1) Err.invalidAccountData
  let fromVerifier ← keyIs pid VERIFIER_ID
  SolanaM.require fromVerifier Err.invalidAccountData
  let v ← loadU8 verdict 0
  if v == 1 then
    return true
  SolanaM.require (v == 0) Err.invalidAccountData
  return false

/-- `cpiPrepare` up to its CPI, statement for statement; returns the instruction buffer. -/
def cpiPreparePre (verifier : AccountView) (rawPk : Ptr) : SolanaM Ptr := do
  let buf ← stackAlloc 976
  let data := buf + 40
  storeU8 data 0 0
  memcpy (data + 1) rawPk 897
  CPI.writeInstruction buf (AccountView.keyPtr verifier) buf 0 data 898
  return buf

/-- `cpiPrepare` from its CPI on, statement for statement. -/
def cpiPreparePost (out buf : Ptr) : SolanaM Bool := do
  let pid := buf + 944
  let rc ← sysInvokeSignedC buf 0 0 0 0
  SolanaM.require (rc == 0) rc
  let n ← getReturnData out 1024 pid
  if n == 0 then
    return false
  let fromVerifier ← keyIs pid VERIFIER_ID
  SolanaM.require (n == 1024 && fromVerifier) Err.invalidAccountData
  return true

/-- **`cpiVerify` is `cpiVerifyPre` then `cpiVerifyPost`**, whose first step is the CPI
    `sysInvokeSignedC buf 0 0 0 0`. So when `cpiVerifyPre … s = .ok buf t`, `t` is the state
    `cpiVerify`'s CPI is made from (the prefix is deterministic). Proved by the monad laws. -/
theorem cpiVerify_factors_at_cpi (verifier pk sig msg msgLen : UInt64) :
    cpiVerify verifier pk sig msg msgLen =
      (cpiVerifyPre verifier pk sig msg msgLen >>= cpiVerifyPost) := by
  unfold cpiVerify cpiVerifyPre cpiVerifyPost
  simp only [bind_assoc, pure_bind]

/-- **`cpiPrepare` is `cpiPreparePre` then `cpiPreparePost`** (as `cpiVerify_factors_at_cpi`). -/
theorem cpiPrepare_factors_at_cpi (verifier rawPk out : UInt64) :
    cpiPrepare verifier rawPk out =
      (cpiPreparePre verifier rawPk >>= cpiPreparePost out) := by
  unfold cpiPrepare cpiPreparePre cpiPreparePost
  simp only [bind_assoc, pure_bind]

/-- `cpiVerify`'s inputs lie at or above the stack pointer (on Agave accounts, instruction data
    and the caller's stack buffers do; `Assumptions.accounts_above_stack`) and do not wrap.
    Discharged for `Vote.verifySlot` by `verifySlot_ok_only_if_verifier_answered_one` (hence
    `approve`, `propose`); `executeWithSigs` uses verifySlot per entry, but no loop-level
    statement is proved. -/
def VerifyInputsAbove (s : SvmState) (pk sig msg msgLen : UInt64) : Prop :=
  s.stackSp.toNat ≤ pk.toNat ∧ pk.toNat + 1024 ≤ 2 ^ 64 ∧
  s.stackSp.toNat ≤ sig.toNat ∧ sig.toNat + 666 ≤ 2 ^ 64 ∧
  s.stackSp.toNat ≤ msg.toNat ∧ msg.toNat + msgLen.toNat ≤ 2 ^ 64

/-- `cpiPrepare`'s raw key lies at or above the stack pointer and does not wrap. -/
def PrepareInputAbove (s : SvmState) (rawPk : UInt64) : Prop :=
  s.stackSp.toNat ≤ rawPk.toNat ∧ rawPk.toNat + 897 ≤ 2 ^ 64

namespace VerdictOrigin

open VerifierPin

/-- What a successful `cpiVerifyPre` run leaves: the buffer is `s.stackSp - 1896`; the state
    keeps the fields the CPI decodes with and nothing at or above the stack pointer changed; the
    instruction words name the `verifier` key, no metas, data at `buf + 40` of `1691 + msgLen`
    bytes; and, with the inputs above the stack pointer, those data bytes are the Verify tag 1,
    the 1024 key bytes, the 666 signature bytes and the `msgLen` message bytes of `s`. -/
theorem cpiVerifyPre_ok {verifier pk sig msg msgLen buf : UInt64} {s t : SvmState}
    (hsp : 1896 ≤ s.stackSp.toNat)
    (h : cpiVerifyPre verifier pk sig msg msgLen s = .ok buf t) :
    buf = s.stackSp - 1896 ∧ Keeps s t ∧ MemAbove s.stackSp.toNat s t ∧
    t.readU64 buf = AccountView.keyPtr verifier ∧ t.readU64 (buf + 16) = 0 ∧
    t.readU64 (buf + 24) = buf + 40 ∧ t.readU64 (buf + 32) = 1691 + msgLen ∧
    msgLen.toNat ≤ 119 ∧
    (VerifyInputsAbove s pk sig msg msgLen →
      memReadBytes t.mem (buf + 40) (1691 + msgLen.toNat) =
        1 :: (memReadBytes s.mem pk 1024 ++ memReadBytes s.mem sig 666 ++
          memReadBytes s.mem msg msgLen.toNat)) := by
  unfold cpiVerifyPre at h
  simp only [bind_ok_iff] at h
  obtain ⟨buf', s1, h1, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, h5, _, s6, h6, _, s7, h7, h⟩ := h
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  obtain ⟨hbuf, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp h1
  obtain ⟨hlen, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h2
  have hs3 := (storeU8_ok_iff _ _ _ _ _ _).mp h3
  rw [show ((1896 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 1896 by decide] at hbuf
  have hb : buf.toNat + 1896 = s.stackSp.toNat := by
    rw [hbuf, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]
    simp only [UInt64.reduceToNat]; omega
  have hlen' : msgLen.toNat ≤ 119 := by simpa [UInt64.le_iff_toNat_le, MAX_VERIFY_MSG] using hlen
  have hlt := s.stackSp.toNat_lt
  have e40 : (buf + 40).toNat = buf.toNat + 40 := toNat_add (by simp; omega)
  have e41 : (buf + 40 + 1).toNat = buf.toNat + 41 := by
    rw [toNat_add (by rw [e40]; simp; omega), e40]; rfl
  have e1065 : (buf + 40 + 1025).toNat = buf.toNat + 1065 := by
    rw [toNat_add (by rw [e40]; simp; omega), e40]; rfl
  have e1731 : (buf + 40 + 1691).toNat = buf.toNat + 1731 := by
    rw [toNat_add (by rw [e40]; simp; omega), e40]; rfl
  have m3 : MemAbove s.stackSp.toNat s s3 := by
    rw [hs3]; exact MemAbove.writeU8 _ _ _ (by rw [u64_add_0, e40]; omega)
  have m4 := MemAbove.memcpy h4 (lo := s.stackSp.toNat) (by rw [e41]; simp; omega)
    (by rw [e41]; simp; omega)
  have m5 := MemAbove.memcpy h5 (lo := s.stackSp.toNat) (by rw [e1065]; simp; omega)
    (by rw [e1065]; simp; omega)
  have m6 := MemAbove.memcpy h6 (lo := s.stackSp.toNat) (by rw [e1731]; omega)
    (by rw [e1731]; omega)
  have w7 := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) h7
  have m7 : MemAbove s.stackSp.toNat s6 t := fun x hx =>
    w7.2.2.2.2.2.2.2.2.2 x (fun hs => by unfold inSpanNat at hs; omega)
  have k3 : Keeps { s with stackSp := buf } s3 := by rw [hs3]; exact Keeps.writeU8 _ _ _
  refine ⟨hbuf, k3.trans ((Keeps.memcpy h4).trans ((Keeps.memcpy h5).trans
      ((Keeps.memcpy h6).trans (Keeps.writeInstruction h7)))),
    m3.trans (m4.trans (m5.trans (m6.trans m7))), w7.2.2.2.2.1, w7.2.2.2.2.2.2.1,
    w7.2.2.2.2.2.2.2.1, w7.2.2.2.2.2.2.2.2.1, hlen', ?_⟩
  -- the data bytes
  rintro ⟨hpk, hpkw, hsg, hsgw, hms, hmsw⟩
  have sp4 := memcpy_spec h4 (by rw [e41]; simp only [UInt64.reduceToNat]; omega)
    (by simp only [UInt64.reduceToNat]; omega)
  have sp5 := memcpy_spec h5 (by rw [e1065]; simp only [UInt64.reduceToNat]; omega)
    (by simp only [UInt64.reduceToNat]; omega)
  have sp6 := memcpy_spec h6 (by rw [e1731]; omega) hmsw
  have f7 : ∀ x : UInt64, buf.toNat + 40 ≤ x.toNat → t.mem x = s6.mem x := fun x hx =>
    w7.2.2.2.2.2.2.2.2.2 x (fun hs => by unfold inSpanNat at hs; omega)
  have f3 : ∀ x : UInt64, x.toNat ≠ buf.toNat + 40 → s3.mem x = s.mem x := fun x hx => by
    rw [hs3]; exact mem_writeU8_ne _ _ _ _ (fun e => by rw [e, u64_add_0, e40] at hx; omega)
  simp only [UInt64.reduceToNat] at sp4 sp5
  rw [show 1691 + msgLen.toNat = (1024 + (666 + msgLen.toNat)) + 1 by omega, memReadBytes,
    memReadBytes_add, memReadBytes_add, List.append_assoc]
  refine cons_congr ?_ (append_congr ?_ (append_congr ?_ ?_))
  · -- the Verify tag
    rw [f7 _ (by rw [e40]; omega), sp6.2 _ (Or.inl (by rw [e40, e1731]; omega)),
      sp5.2 _ (Or.inl (by rw [e40, e1065]; omega)), sp4.2 _ (Or.inl (by rw [e40, e41]; omega)),
      hs3, u64_add_0, mem_writeU8_same]
  · -- the key bytes
    refine memReadBytes_congr _ _ _ _ _ fun i hi => ?_
    have hx : (buf + 40 + 1 + UInt64.ofNat i).toNat = buf.toNat + 41 + i := by
      rw [addN_toNat _ _ (by rw [e41]; omega), e41]
    have hp : (pk + UInt64.ofNat i).toNat = pk.toNat + i := addN_toNat _ _ (by omega)
    rw [f7 _ (by omega), sp6.2 _ (Or.inl (by rw [e1731]; omega)),
      sp5.2 _ (Or.inl (by rw [e1065]; omega)), sp4.1 i hi, f3 _ (by omega)]
  · -- the signature bytes
    refine memReadBytes_congr _ _ _ _ _ fun i hi => ?_
    have hx : (buf + 40 + 1 + UInt64.ofNat 1024 + UInt64.ofNat i).toNat =
        buf.toNat + 1065 + i := by
      rw [addN_toNat _ _ (by rw [addN_toNat _ _ (by rw [e41]; omega), e41]; omega),
        addN_toNat _ _ (by rw [e41]; omega), e41]
    have hp : (sig + UInt64.ofNat i).toNat = sig.toNat + i := addN_toNat _ _ (by omega)
    rw [f7 _ (by omega), sp6.2 _ (Or.inl (by rw [e1731]; omega)),
      mem_congr_toNat s5.mem (y := buf + 40 + 1025 + UInt64.ofNat i)
        (by rw [hx, addN_toNat _ _ (by rw [e1065]; omega), e1065]),
      sp5.1 i hi, sp4.2 _ (Or.inr (by rw [e41]; omega)), f3 _ (by omega)]
  · -- the message bytes
    refine memReadBytes_congr _ _ _ _ _ fun i hi => ?_
    have hx : (buf + 40 + 1 + UInt64.ofNat 1024 + UInt64.ofNat 666 + UInt64.ofNat i).toNat =
        buf.toNat + 1731 + i := by
      rw [addN_toNat _ _ (by
          rw [addN_toNat _ _ (by rw [addN_toNat _ _ (by rw [e41]; omega), e41]; omega),
            addN_toNat _ _ (by rw [e41]; omega), e41]; omega),
        addN_toNat _ _ (by rw [addN_toNat _ _ (by rw [e41]; omega), e41]; omega),
        addN_toNat _ _ (by rw [e41]; omega), e41]
    have hp : (msg + UInt64.ofNat i).toNat = msg.toNat + i := addN_toNat _ _ (by omega)
    rw [f7 _ (by omega),
      mem_congr_toNat s6.mem (y := buf + 40 + 1691 + UInt64.ofNat i)
        (by rw [hx, addN_toNat _ _ (by rw [e1731]; omega), e1731]),
      sp6.1 i hi, sp5.2 _ (Or.inr (by rw [e1065]; omega)), sp4.2 _ (Or.inr (by rw [e41]; omega)),
      f3 _ (by omega)]

/-- `cpiPreparePre`'s counterpart of `cpiVerifyPre_ok` (976-byte buffer; data: the Prepare tag 0
    and the 897 raw key bytes of `s`). -/
theorem cpiPreparePre_ok {verifier rawPk buf : UInt64} {s t : SvmState}
    (hsp : 976 ≤ s.stackSp.toNat)
    (h : cpiPreparePre verifier rawPk s = .ok buf t) :
    buf = s.stackSp - 976 ∧ Keeps s t ∧ MemAbove s.stackSp.toNat s t ∧
    t.readU64 buf = AccountView.keyPtr verifier ∧ t.readU64 (buf + 16) = 0 ∧
    t.readU64 (buf + 24) = buf + 40 ∧ t.readU64 (buf + 32) = 898 ∧
    (PrepareInputAbove s rawPk →
      memReadBytes t.mem (buf + 40) 898 = 0 :: memReadBytes s.mem rawPk 897) := by
  unfold cpiPreparePre at h
  simp only [bind_ok_iff] at h
  obtain ⟨buf', s1, h1, _, s3, h3, _, s4, h4, _, s7, h7, h⟩ := h
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  obtain ⟨hbuf, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp h1
  have hs3 := (storeU8_ok_iff _ _ _ _ _ _).mp h3
  rw [show ((976 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 976 by decide] at hbuf
  have hb : buf.toNat + 976 = s.stackSp.toNat := by
    rw [hbuf, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]
    simp only [UInt64.reduceToNat]; omega
  have hlt := s.stackSp.toNat_lt
  have e40 : (buf + 40).toNat = buf.toNat + 40 := toNat_add (by simp; omega)
  have e41 : (buf + 40 + 1).toNat = buf.toNat + 41 := by
    rw [toNat_add (by rw [e40]; simp; omega), e40]; rfl
  have m3 : MemAbove s.stackSp.toNat s s3 := by
    rw [hs3]; exact MemAbove.writeU8 _ _ _ (by rw [u64_add_0, e40]; omega)
  have m4 := MemAbove.memcpy h4 (lo := s.stackSp.toNat) (by rw [e41]; simp; omega)
    (by rw [e41]; simp; omega)
  have w7 := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) h7
  have m7 : MemAbove s.stackSp.toNat s4 t := fun x hx =>
    w7.2.2.2.2.2.2.2.2.2 x (fun hs => by unfold inSpanNat at hs; omega)
  have k3 : Keeps { s with stackSp := buf } s3 := by rw [hs3]; exact Keeps.writeU8 _ _ _
  refine ⟨hbuf, k3.trans ((Keeps.memcpy h4).trans (Keeps.writeInstruction h7)),
    m3.trans (m4.trans m7), w7.2.2.2.2.1, w7.2.2.2.2.2.2.1, w7.2.2.2.2.2.2.2.1,
    w7.2.2.2.2.2.2.2.2.1, ?_⟩
  rintro ⟨hpk, hpkw⟩
  have sp4 := memcpy_spec h4 (by rw [e41]; simp only [UInt64.reduceToNat]; omega)
    (by simp only [UInt64.reduceToNat]; omega)
  have f7 : ∀ x : UInt64, buf.toNat + 40 ≤ x.toNat → t.mem x = s4.mem x := fun x hx =>
    w7.2.2.2.2.2.2.2.2.2 x (fun hs => by unfold inSpanNat at hs; omega)
  simp only [UInt64.reduceToNat] at sp4
  rw [show (898 : Nat) = 897 + 1 from rfl, memReadBytes]
  refine cons_congr ?_ ?_
  · rw [f7 _ (by rw [e40]; omega), sp4.2 _ (Or.inl (by rw [e40, e41]; omega)), hs3, u64_add_0,
      mem_writeU8_same]
  · refine memReadBytes_congr _ _ _ _ _ fun i hi => ?_
    have hx : (buf + 40 + 1 + UInt64.ofNat i).toNat = buf.toNat + 41 + i := by
      rw [addN_toNat _ _ (by rw [e41]; omega), e41]
    have hp : (rawPk + UInt64.ofNat i).toNat = rawPk.toNat + i := addN_toNat _ _ (by omega)
    rw [f7 _ (by omega), sp4.1 i hi, hs3]
    exact mem_writeU8_ne _ _ _ _ (fun e => by rw [e, u64_add_0, e40] at hp; omega)

end VerdictOrigin

end LeanBunker.Proofs
