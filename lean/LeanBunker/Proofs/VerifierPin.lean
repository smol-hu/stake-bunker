/-
  LeanBunker.Proofs.VerifierPin — item 1 of layer ② (`docs/LEAN.md` §2): the verify and prepare
  CPIs target the pinned `falcon-verify` program, and `cpiVerify`'s `true` is used only after the
  return-data checks.
-/
import LeanBunker.Verifier
import LeanBunker.Proofs.Basic

open LeanSVM LeanSVM.Verify

namespace LeanBunker.Proofs

open Lib

/-- `VERIFIER_ID` as a lean-svm `Pubkey` (the same four little-endian words). -/
def verifierKey : Pubkey :=
  ⟨VERIFIER_ID.1, VERIFIER_ID.2.1, VERIFIER_ID.2.2.1, VERIFIER_ID.2.2.2⟩

/-- An invocation of the pinned verifier: its program id (the 32 bytes at `progKeyPtr`, in the
    memory the CPI is made from) is `VERIFIER_ID`, and it passes no account metas, no account
    infos and no signer seeds (so the callee can neither write any account nor sign as the
    bunker). -/
def ToVerifier (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  memReadPubkey mem inv.progKeyPtr = verifierKey ∧ inv.metasLen = 0 ∧ inv.infos = [] ∧
    inv.seedsLen = 0

namespace VerifierPin

theorem keyIs_hfree (p : Ptr) (w : CPI.PubkeyWords) : HFree (keyIs p w) := by
  unfold keyIs; hfree

theorem keyIs_ok {p : Ptr} {w : CPI.PubkeyWords} {s s' : SvmState} {b : Bool}
    (h : keyIs p w s = .ok b s') :
    s' = s ∧ (b = true ↔ readPubkey s p = ⟨w.1, w.2.1, w.2.2.1, w.2.2.2⟩) := by
  unfold keyIs at h
  simp only [bind_ok_iff, loadU64_ok_iff, pure_ok_iff] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  simp only [readPubkey, Pubkey.mk.injEq, Bool.and_eq_true, beq_iff_eq, u64_add_0, and_assoc]

theorem writeInstruction_hfree (a b c d e f : UInt64) :
    HFree (CPI.writeInstruction a b c d e f) := by
  unfold CPI.writeInstruction; hfree

/-- The part of `cpiVerify` after the CPI makes no CPI. -/
theorem cpiVerify_tail_hfree (buf : Ptr) (rc : UInt64) :
    HFree (do
      SolanaM.require (rc == 0) rc
      let n ← getReturnData (buf + 1888) 1 (buf + 1856)
      SolanaM.require (n == 1) Err.invalidAccountData
      let fromVerifier ← keyIs (buf + 1856) VERIFIER_ID
      SolanaM.require fromVerifier Err.invalidAccountData
      let v ← loadU8 (buf + 1888)
      if (v == 1) = true then pure true
        else do
          SolanaM.require (v == 0) Err.invalidAccountData
          pure false) := by
  have := keyIs_hfree; hfree

/-- `toNat` of `a + k` without wrap. -/
theorem toNat_add {a k : UInt64} (h : a.toNat + k.toNat < 2 ^ 64) :
    (a + k).toNat = a.toNat + k.toNat := u64_add_toNat_noWrap h

/-! #### Return-data fields are untouched before the read -/

/-- `m` leaves the return-data fields as they were. -/
def KeepsRD {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', m s = .ok a s' →
    s'.returnData = s.returnData ∧ s'.returnDataProgramId = s.returnDataProgramId

theorem KeepsRD.memcpy (d src l : UInt64) : KeepsRD (LeanSVM.memcpy d src l) := by
  intro s a s' h
  unfold LeanSVM.memcpy sysMemcpy at h
  split at h
  · cases h
  · simp only [SvmStep.ok.injEq, true_and] at h
    subst h
    suffices ∀ (n : Nat) (st : SvmState), (sysMemcpy.loop d src l n st).returnData = st.returnData ∧
        (sysMemcpy.loop d src l n st).returnDataProgramId = st.returnDataProgramId from this _ _
    intro n; induction n with
    | zero => intro st; exact ⟨rfl, rfl⟩
    | succ k ih => intro st; simp only [sysMemcpy.loop]; exact ih _

theorem KeepsRD.writeInstruction (a b c d e f : UInt64) :
    KeepsRD (CPI.writeInstruction a b c d e f) := by
  intro s u s' h
  unfold CPI.writeInstruction storeU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind] at h; cases h; exact ⟨rfl, rfl⟩

theorem KeepsRD.invoke (ix ip il sp sl : UInt64) : KeepsRD (sysInvokeSignedC ix ip il sp sl) := by
  intro s a s' h
  unfold sysInvokeSignedC at h
  repeat' (first | (split at h) | (dsimp only at h))
  all_goals (first | (cases h; exact ⟨rfl, rfl⟩) | (simp only [SvmStep.ok.injEq] at h; obtain ⟨_, rfl⟩ := h; exact ⟨rfl, rfl⟩))

/-! #### Reading 32 written bytes as four words -/

/-- The byte map holding `bs` from address 0 (0 elsewhere). -/
def bytesMem (bs : List UInt8) : UInt64 → UInt8 := fun a => bs.getD a.toNat 0

/-- `bs` read as four little-endian `u64` words (how `keyIs` reads a 32-byte key). -/
def wordsLE (bs : List UInt8) : Pubkey := memReadPubkey (bytesMem bs) 0

theorem writeBytes_mem_at (s : SvmState) (p : UInt64) (bs : List UInt8)
    (hw : p.toNat + bs.length ≤ 2 ^ 64) (c : UInt64) (hc : c.toNat < bs.length) :
    (s.writeBytes p bs).mem (p + c) = bs.getD c.toNat 0 := by
  induction bs generalizing s p c with
  | nil => simp at hc
  | cons b bs ih =>
    simp only [SvmState.writeBytes]
    simp only [List.length_cons] at hw hc
    by_cases h0 : c.toNat = 0
    · have hc0 : c = 0 := UInt64.toNat_inj.mp (by rw [h0]; rfl)
      subst hc0
      cases bs with
      | nil => simp [SvmState.writeBytes, SvmState.writeU8]
      | cons b2 bs2 =>
        simp only [List.length_cons] at hw
        rw [u64_add_0, SvmState.writeBytes_mem_outside _ (p + 1) _ p
          (by rw [toNat_add (by simp; omega)]; simp; omega)
          (Or.inl (by rw [toNat_add (by simp; omega)]; simp))]
        simp [SvmState.writeU8]
    · have e : p + c = (p + 1) + (c - 1) := by
        apply UInt64.toNat_inj.mp
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hc1 : (c - 1).toNat = c.toNat - 1 := by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
        rw [toNat_add (by omega), toNat_add (by rw [toNat_add (by rw [h1]; omega), hc1, h1]; omega),
          toNat_add (by rw [h1]; omega), hc1, h1]
        omega
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hc1 : (c - 1).toNat = c.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
      rw [e, ih _ _ (by rw [toNat_add (by rw [h1]; omega), h1]; omega) _ (by rw [hc1]; omega), hc1]
      obtain ⟨k, hk⟩ : ∃ k, c.toNat = k + 1 := ⟨c.toNat - 1, by omega⟩
      rw [hk]; simp

theorem memReadU64_congr (m1 m2 : UInt64 → UInt8) (a1 a2 : UInt64)
    (h : ∀ i : UInt64, i.toNat < 8 → m1 (a1 + i) = m2 (a2 + i)) :
    memReadU64 m1 a1 = memReadU64 m2 a2 := by
  unfold memReadU64 memReadU32
  have e0 := h 0 (by decide); rw [u64_add_0, u64_add_0] at e0
  have e1 := h 1 (by decide)
  have e2 := h 2 (by decide)
  have e3 := h 3 (by decide)
  have e4 := h 4 (by decide)
  have e5 := h 5 (by decide)
  have e6 := h 6 (by decide)
  have e7 := h 7 (by decide)
  simp only [u64_add_assoc] at *
  rw [e0, e1, e2, e3, e4]
  rw [show (4 : UInt64) + 1 = 5 by decide, show (4 : UInt64) + 2 = 6 by decide,
    show (4 : UInt64) + 3 = 7 by decide, e5, e6, e7]

theorem readPubkey_writeBytes32 (s : SvmState) (p : UInt64) (bs : List UInt8)
    (hl : bs.length = 32) (hw : p.toNat + 32 ≤ 2 ^ 64) :
    readPubkey (s.writeBytes p bs) p = wordsLE bs := by
  unfold wordsLE memReadPubkey readPubkey
  have hm : ∀ c : UInt64, c.toNat < 32 → (s.writeBytes p bs).mem (p + c) = bytesMem bs (0 + c) :=
    fun c hc => by
      rw [writeBytes_mem_at s p bs (by omega) c (by omega)]
      simp [bytesMem]
  have word : ∀ k : UInt64, k.toNat ≤ 24 →
      memReadU64 (s.writeBytes p bs).mem (p + k) = memReadU64 (bytesMem bs) (0 + k) := by
    intro k hk
    apply memReadU64_congr
    intro i hi
    rw [u64_add_assoc, u64_add_assoc]
    exact hm (k + i) (by rw [toNat_add (by omega)]; omega)
  have w0 := word 0 (by decide); rw [u64_add_0] at w0
  have w8 := word 8 (by decide)
  have w16 := word 16 (by decide)
  have w24 := word 24 (by decide)
  simp only [← memReadU64_eq_readU64, w0, w8, w16, w24]
  simp

end VerifierPin

open VerifierPin in
/-- Every CPI `cpiVerify` can make from `s` is to the pinned verifier, with no accounts and no
    signer seeds — provided the `verifier` account's key is `VERIFIER_ID` when it is called and the
    key lies at or above the stack pointer (accounts are at `ACC_MEM_LO = 0x400000000` and up,
    the stack below `0x300000000`). The program id the CPI passes is the account's key pointer;
    the 1896-byte buffer `cpiVerify` fills before the CPI is below the stack pointer, so the key
    bytes are still `VERIFIER_ID` at the CPI. -/
theorem cpiVerify_pinned (verifier pk sig msg msgLen : UInt64) (s : SvmState)
    (hkey : readPubkey s (AccountView.keyPtr verifier) = verifierKey)
    (hlo : s.stackSp.toNat ≤ (AccountView.keyPtr verifier).toNat)
    (hnw : (AccountView.keyPtr verifier).toNat + 32 ≤ 2 ^ 64)
    (hsp : 1896 ≤ s.stackSp.toNat) :
    DependsOnly ToVerifier (cpiVerify verifier pk sig msg msgLen) s := by
  unfold cpiVerify
  refine DependsOnly.bind_free (HFree.stackAlloc _) fun buf s1 h1 => ?_
  obtain ⟨hbuf, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp h1
  have hb : buf.toNat + 1896 = s.stackSp.toNat := by
    rw [hbuf, show ((1896 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 1896 by decide,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]
    simp only [UInt64.reduceToNat]; omega
  refine DependsOnly.bind_free (HFree.require _ _) fun _ s2 h2 => ?_
  obtain ⟨hlen, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h2
  have hlen' : msgLen.toNat ≤ 119 := by simpa [UInt64.le_iff_toNat_le, MAX_VERIFY_MSG] using hlen
  refine DependsOnly.bind_free (HFree.storeU8 _ _ _) fun _ s3 h3 => ?_
  obtain ⟨-, rfl⟩ := (storeU8_ok_iff _ _ _ _ _ _).mp h3
  refine DependsOnly.bind_free (HFree.memcpy _ _ _) fun _ s4 h4 => ?_
  refine DependsOnly.bind_free (HFree.memcpy _ _ _) fun _ s5 h5 => ?_
  refine DependsOnly.bind_free (HFree.memcpy _ _ _) fun _ s6 h6 => ?_
  refine DependsOnly.bind_free (writeInstruction_hfree _ _ _ _ _ _) fun _ s7 h7 => ?_
  have hlt := s.stackSp.toNat_lt
  have e40 : (buf + 40).toNat = buf.toNat + 40 := toNat_add (by simp; omega)
  have e41 : (buf + 40 + 1).toNat = buf.toNat + 41 := by rw [toNat_add (by rw [e40]; simp; omega), e40]; rfl
  have e1065 : (buf + 40 + 1025).toNat = buf.toNat + 1065 := by
    rw [toNat_add (by rw [e40]; simp; omega), e40]; rfl
  have e1731 : (buf + 40 + 1691).toNat = buf.toNat + 1731 := by
    rw [toNat_add (by rw [e40]; simp; omega), e40]; rfl
  have m3 : MemAbove s.stackSp.toNat s
      ({ s with stackSp := buf }.writeU8 (buf + 40 + 0) 1) :=
    MemAbove.writeU8 _ _ _ (by rw [u64_add_0, e40]; omega)
  have m4 := MemAbove.memcpy h4 (lo := s.stackSp.toNat) (by rw [e41]; simp; omega)
    (by rw [e41]; simp; omega)
  have m5 := MemAbove.memcpy h5 (lo := s.stackSp.toNat) (by rw [e1065]; simp; omega)
    (by rw [e1065]; simp; omega)
  have m6 := MemAbove.memcpy h6 (lo := s.stackSp.toNat) (by rw [e1731]; omega) (by rw [e1731]; omega)
  have w7 := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) h7
  have m7 : MemAbove s.stackSp.toNat s6 s7 := fun x hx =>
    w7.2.2.2.2.2.2.2.2.2 x (fun hs => by unfold inSpanNat at hs; omega)
  have mAll := m3.trans (m4.trans (m5.trans (m6.trans m7)))
  refine DependsOnly.bind (DependsOnly.invoke ?_) ?_ fun h rc t _ => ?_
  · refine ⟨?_, ?_, rfl, rfl⟩
    · show memReadPubkey s7.mem (memReadU64 s7.mem buf) = verifierKey
      rw [memReadU64_eq_readU64, w7.2.2.2.2.1, memReadPubkey_eq_readPubkey,
        mAll.readPubkey hlo hnw, hkey]
    · show memReadU64 s7.mem (buf + 16) = 0
      rw [memReadU64_eq_readU64, w7.2.2.2.2.2.2.1]
  · intro h rc t hr
    have := DependsOnly.invoke_keeps _ _ _ _ _ _ _ _ hr
    simpa using this
  · exact DependsOnly.of_hfree (cpiVerify_tail_hfree buf rc) t

open VerifierPin in
/-- `cpiPrepare`'s counterpart of `cpiVerify_pinned` (976-byte buffer). -/
theorem cpiPrepare_pinned (verifier rawPk out : UInt64) (s : SvmState)
    (hkey : readPubkey s (AccountView.keyPtr verifier) = verifierKey)
    (hlo : s.stackSp.toNat ≤ (AccountView.keyPtr verifier).toNat)
    (hnw : (AccountView.keyPtr verifier).toNat + 32 ≤ 2 ^ 64)
    (hsp : 976 ≤ s.stackSp.toNat) :
    DependsOnly ToVerifier (cpiPrepare verifier rawPk out) s := by
  unfold cpiPrepare
  refine DependsOnly.bind_free (HFree.stackAlloc _) fun buf s1 h1 => ?_
  obtain ⟨hbuf, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp h1
  have hb : buf.toNat + 976 = s.stackSp.toNat := by
    rw [hbuf, show ((976 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 976 by decide,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]
    simp only [UInt64.reduceToNat]; omega
  refine DependsOnly.bind_free (HFree.storeU8 _ _ _) fun _ s3 h3 => ?_
  obtain ⟨-, rfl⟩ := (storeU8_ok_iff _ _ _ _ _ _).mp h3
  refine DependsOnly.bind_free (HFree.memcpy _ _ _) fun _ s4 h4 => ?_
  refine DependsOnly.bind_free (writeInstruction_hfree _ _ _ _ _ _) fun _ s7 h7 => ?_
  have hlt := s.stackSp.toNat_lt
  have e40 : (buf + 40).toNat = buf.toNat + 40 := toNat_add (by simp; omega)
  have e41 : (buf + 40 + 1).toNat = buf.toNat + 41 := by
    rw [toNat_add (by rw [e40]; simp; omega), e40]; rfl
  have m3 : MemAbove s.stackSp.toNat s
      ({ s with stackSp := buf }.writeU8 (buf + 40 + 0) 0) :=
    MemAbove.writeU8 _ _ _ (by rw [u64_add_0, e40]; omega)
  have m4 := MemAbove.memcpy h4 (lo := s.stackSp.toNat) (by rw [e41]; simp; omega)
    (by rw [e41]; simp; omega)
  have w7 := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) h7
  have m7 : MemAbove s.stackSp.toNat s4 s7 := fun x hx =>
    w7.2.2.2.2.2.2.2.2.2 x (fun hs => by unfold inSpanNat at hs; omega)
  have mAll := m3.trans (m4.trans m7)
  refine DependsOnly.bind (DependsOnly.invoke ?_) ?_ fun h rc t _ => ?_
  · refine ⟨?_, ?_, rfl, rfl⟩
    · show memReadPubkey s7.mem (memReadU64 s7.mem buf) = verifierKey
      rw [memReadU64_eq_readU64, w7.2.2.2.2.1, memReadPubkey_eq_readPubkey,
        mAll.readPubkey hlo hnw, hkey]
    · show memReadU64 s7.mem (buf + 16) = 0
      rw [memReadU64_eq_readU64, w7.2.2.2.2.2.2.1]
  · intro h rc t hr
    have := DependsOnly.invoke_keeps _ _ _ _ _ _ _ _ hr
    simpa using this
  · exact DependsOnly.of_hfree (by have := keyIs_hfree; hfree) t

open VerifierPin in
/-- `cpiVerify`'s `true` is used only after the checks on what it read back. If `cpiVerify`
    returns `true`, then the return data it read after the CPI (`sol_get_return_data`) had
    length 1 (compared as a u64), its byte was 1, and its program id (the 32 bytes the syscall
    writes, i.e. `pad32 returnDataProgramId`, read as `keyIs` reads it) was `VERIFIER_ID`.

    In lean-svm's model a CPI does not set return data (`sysInvokeSignedC` changes only memory
    and the allocation counter), and no other step of `cpiVerify` touches the return-data fields,
    so the data read is the state's `returnData` / `returnDataProgramId` on entry; the conclusion is
    stated about those. This is a property of the bunker's code (what it checks before using the
    verdict), NOT a claim that the verdict came from the verifier program: lean-svm cannot express
    a callee leaving return data, so nothing here connects the data to `falcon-verify`'s
    execution. -/
theorem cpiVerify_true_only_after_checks (verifier pk sig msg msgLen : UInt64) (s s' : SvmState)
    (hsp : 1896 ≤ s.stackSp.toNat)
    (h : cpiVerify verifier pk sig msg msgLen s = .ok true s') :
    UInt64.ofNat s.returnData.length = 1 ∧ s.returnData.head? = some 1 ∧
      wordsLE (pad32 s.returnDataProgramId) = verifierKey := by
  unfold cpiVerify at h
  simp only [bind_ok_iff] at h
  obtain ⟨buf, s1, h1, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, h5, _, s6, h6, _, s7, h7,
    rc, s8, h8, _, s9, h9, n, s10, h10, _, s11, h11, b, s12, h12, _, s13, h13, v, s14, h14, h⟩ := h
  obtain ⟨hbuf, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp h1
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h2
  obtain ⟨-, rfl⟩ := (storeU8_ok_iff _ _ _ _ _ _).mp h3
  have r4 := KeepsRD.memcpy _ _ _ _ _ _ h4
  have r5 := KeepsRD.memcpy _ _ _ _ _ _ h5
  have r6 := KeepsRD.memcpy _ _ _ _ _ _ h6
  have r7 := KeepsRD.writeInstruction _ _ _ _ _ _ _ _ _ h7
  have r8 := KeepsRD.invoke _ _ _ _ _ _ _ _ h8
  have rd : s8.returnData = s.returnData := by
    rw [r8.1, r7.1, r6.1, r5.1, r4.1]; rfl
  have rdp : s8.returnDataProgramId = s.returnDataProgramId := by
    rw [r8.2, r7.2, r6.2, r5.2, r4.2]; rfl
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h9
  have hb : buf.toNat + 1896 = s.stackSp.toNat := by
    rw [hbuf, show ((1896 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 1896 by decide,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]
    simp only [UInt64.reduceToNat]; omega
  have hlt := s.stackSp.toNat_lt
  have e1856 : (buf + 1856).toNat = buf.toNat + 1856 := toNat_add (by simp; omega)
  have e1888 : (buf + 1888).toNat = buf.toNat + 1888 := toNat_add (by simp; omega)
  -- the read-back
  unfold getReturnData sysGetReturnData at h10
  rw [rd, rdp] at h10
  dsimp only at h10
  split at h10
  next hz =>
    -- nothing copied: n is the full length, which must then be 0
    simp only [SvmStep.ok.injEq] at h10
    obtain ⟨rfl, rfl⟩ := h10
    obtain ⟨hn, -⟩ := (require_ok_iff _ _ _ _ _).mp h11
    have : s.returnData.length = 0 := by
      have := beq_iff_eq.mp hz; simp at this; simp [this]
    rw [this] at hn; simp at hn
  next hz =>
    split at h10
    next => cases h10
    next =>
      simp only [SvmStep.ok.injEq] at h10
      obtain ⟨rfl, rfl⟩ := h10
      obtain ⟨hn, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h11
      have hpos : 0 < s.returnData.length := by
        apply Nat.pos_of_ne_zero; intro h0; apply hz; simp [h0]
      obtain ⟨rfl, hk⟩ := keyIs_ok h12
      obtain ⟨hbt, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h13
      obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp h14
      refine ⟨beq_iff_eq.mp hn, ?_, ?_⟩
      · -- the verdict byte read is the first return-data byte
        split at h
        · rename_i hv
          have hv' := beq_iff_eq.mp hv
          have hmin : min (1 : UInt64).toNat s.returnData.length = 1 := by simp; omega
          rw [hmin] at hv'
          unfold SvmState.readU8 at hv'
          rw [u64_add_0, SvmState.writeBytes_mem_outside _ (buf + 1856) _ (buf + 1888)
            (by rw [pad32_length, e1856]; omega) (by rw [pad32_length, e1856, e1888]; omega)] at hv'
          have := writeBytes_mem_at s9 (buf + 1888) (s.returnData.take 1)
            (by simp; omega) 0 (by simp; omega)
          rw [u64_add_0] at this
          rw [this] at hv'
          cases hr : s.returnData with
          | nil => simp [hr] at hpos
          | cons x xs => rw [hr] at hv'; simp at hv'; simp [hv']
        · rw [bind_ok_iff] at h
          obtain ⟨_, _, _, h⟩ := h
          simp at h
      · rw [← readPubkey_writeBytes32 _ (buf + 1856) _ (pad32_length _) (by rw [e1856]; omega)]
        exact hk.mp hbt

/-- `checkVerifier` (run by every handler that takes the verifier account, before any CPI) passes
    only if the account's key is `VERIFIER_ID`, and changes nothing: it discharges the `hkey`
    hypothesis of `verify_cpi_targets_pinned_verifier` at the point it runs. -/
theorem checkVerifier_ok {acc : AccountView} {s s' : SvmState} {u : Unit}
    (h : checkVerifier acc s = .ok u s') :
    s' = s ∧ readPubkey s (AccountView.keyPtr acc) = verifierKey := by
  unfold checkVerifier at h
  rw [bind_ok_iff] at h
  obtain ⟨b, s1, h1, h2⟩ := h
  obtain ⟨rfl, hk⟩ := VerifierPin.keyIs_ok h1
  obtain ⟨hb, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h2
  exact ⟨rfl, hk.mp hb⟩

/-- **Item 1 (`docs/LEAN.md` §2): the verifier CPIs are pinned.** From any state `s` in which the
    `verifier` account's key is `VERIFIER_ID` (what `checkVerifier_ok` gives) and lies at or above
    the stack pointer, with stack room for the call's buffer:
    the outcome of `cpiVerify` / `cpiPrepare` (result or error code, and the whole final state
    except the handler field) is the same under ANY two CPI handlers that answer every
    `ToVerifier` invocation alike. lean-svm models the callee of every CPI as the state's
    `cpiHandler`, an arbitrary function of (memory, invocation); quantifying over all pairs of
    handlers means: whatever any non-verifier program would do, and whether or not a CPI to it
    happened, nothing observable depends on it, so every CPI that can affect the run is an
    invocation of the program whose id is `VERIFIER_ID`, passing no account metas, no account
    infos and no signer seeds. (A CPI to another program whose answer were ignored entirely would
    also pass this test; neither function has such a CPI — each makes exactly one, and it is
    `ToVerifier`, see the proof of `cpiVerify_pinned`.)
    FUNCTION-LEVEL ONLY: `hkey` is what `checkVerifier_ok` gives where `checkVerifier` runs, but
    the frame from there to the call sites (that the key bytes are still `VERIFIER_ID` when
    `approve` / `propose` / `addKey` / `executeWithSigs` reach `cpiVerify` / `cpiPrepare`) is NOT
    proved.
    Non-vacuity: `cpiVerify_reaches_verifier_cpi` / `cpiPrepare_reaches_verifier_cpi` exhibit a
    state where two handlers that differ ONLY on invocations whose program id is `VERIFIER_ID`
    give different outcomes, so the CPI is really reached and really targets `VERIFIER_ID`.
    What the code at `VERIFIER_ID` is, is the deployment assumption
    `Assumptions.verifier_program_is_falcon_verify`; this theorem does not touch it. -/
theorem verify_cpi_targets_pinned_verifier (verifier : AccountView) (s : SvmState)
    (hkey : readPubkey s (AccountView.keyPtr verifier) = verifierKey)
    (hlo : s.stackSp.toNat ≤ (AccountView.keyPtr verifier).toNat)
    (hnw : (AccountView.keyPtr verifier).toNat + 32 ≤ 2 ^ 64) :
    (∀ pk sig msg msgLen, 1896 ≤ s.stackSp.toNat →
      DependsOnly ToVerifier (cpiVerify verifier pk sig msg msgLen) s) ∧
    (∀ rawPk out, 976 ≤ s.stackSp.toNat →
      DependsOnly ToVerifier (cpiPrepare verifier rawPk out) s) :=
  ⟨fun pk sig msg msgLen hsp => cpiVerify_pinned verifier pk sig msg msgLen s hkey hlo hnw hsp,
   fun rawPk out hsp => cpiPrepare_pinned verifier rawPk out s hkey hlo hnw hsp⟩

end LeanBunker.Proofs
