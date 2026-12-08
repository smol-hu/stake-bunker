/-
  LeanBunker.Proofs.VerdictOrigin — where `cpiVerify`'s `true` comes from. Since lean-svm d27a8bf
  a successful CPI replaces the return data with the callee model's answer, the state's
  `cpiReturnDataHandler` (`sysInvokeSignedC_returnData_spec`). This module proves, under
  `cpiVerify_pinned`'s hypotheses, that `cpiVerify` returns `true` only if that handler, asked
  about the invocation decoded at `cpiVerify`'s instruction address (from a memory equal to the
  entry memory at and above the stack pointer; in the proof, the memory of `cpiVerify`'s CPI),
  which is `ToVerifier`, answered a program id whose 32 reported bytes (`pad32`) are
  `VERIFIER_ID`'s and data starting with byte 1 whose length is 1 as a u64; with Agave's
  1024-byte return-data cap (`Assumptions.ReturnDataWithinMax`) the data is exactly `[1]`.
  Likewise `cpiPrepare` returns `true` only if the handler answered `VERIFIER_ID` and data of
  length 1024 (as a u64).
  What code runs at `VERIFIER_ID` is outside lean-svm's model and stays the deployment assumption
  `Assumptions.verifier_program_is_falcon_verify`.
-/
import LeanBunker.Proofs.VerifierPin
import LeanBunker.Proofs.Assumptions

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

/-! #### `cpiVerify`'s one CPI -/

/-- If `cpiVerify` returns `true` from `s`, then it made the CPI `sysInvokeSignedC buf 0 0 0 0`
    (`buf = s.stackSp - 1896`) from a state `t` that differs from `s` only below `s`'s stack
    pointer (and in fields the CPI does not read), with the instruction at `buf` naming the
    `verifier` account's key, no metas and `1691 + msgLen` data bytes; the CPI returned 0, and the
    return data of the final state is the return data right after the CPI. -/
theorem cpiVerify_true_cpi (verifier pk sig msg msgLen : UInt64) (s s' : SvmState)
    (hsp : 1896 ≤ s.stackSp.toNat)
    (h : cpiVerify verifier pk sig msg msgLen s = .ok true s') :
    ∃ t t', Keeps s t ∧ MemAbove s.stackSp.toNat s t ∧
      t.readU64 (s.stackSp - 1896) = AccountView.keyPtr verifier ∧
      t.readU64 (s.stackSp - 1896 + 16) = 0 ∧
      t.readU64 (s.stackSp - 1896 + 32) = 1691 + msgLen ∧
      sysInvokeSignedC (s.stackSp - 1896) 0 0 0 0 t = .ok 0 t' ∧
      s'.returnData = t'.returnData ∧ s'.returnDataProgramId = t'.returnDataProgramId := by
  unfold cpiVerify at h
  simp only [bind_ok_iff] at h
  obtain ⟨buf, s1, h1, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, h5, _, s6, h6, _, s7, h7,
    rc, s8, h8, _, s9, h9, n, s10, h10, _, s11, h11, b, s12, h12, _, s13, h13, v, s14, h14, h⟩ := h
  obtain ⟨hbuf, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp h1
  obtain ⟨hlen, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h2
  obtain ⟨-, rfl⟩ := (storeU8_ok_iff _ _ _ _ _ _).mp h3
  obtain ⟨hrc, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h9
  obtain rfl : rc = 0 := beq_iff_eq.mp hrc
  rw [show ((1896 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 1896 by decide] at hbuf
  subst hbuf
  have hb : (s.stackSp - 1896).toNat + 1896 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]
    simp only [UInt64.reduceToNat]; omega
  have hlen' : msgLen.toNat ≤ 119 := by simpa [UInt64.le_iff_toNat_le, MAX_VERIFY_MSG] using hlen
  -- the state before the CPI: same as `s` at and above the stack pointer (as in `cpiVerify_pinned`)
  have hlt := s.stackSp.toNat_lt
  have e40 : (s.stackSp - 1896 + 40).toNat = (s.stackSp - 1896).toNat + 40 :=
    toNat_add (by simp; omega)
  have e41 : (s.stackSp - 1896 + 40 + 1).toNat = (s.stackSp - 1896).toNat + 41 := by
    rw [toNat_add (by rw [e40]; simp; omega), e40]; rfl
  have e1065 : (s.stackSp - 1896 + 40 + 1025).toNat = (s.stackSp - 1896).toNat + 1065 := by
    rw [toNat_add (by rw [e40]; simp; omega), e40]; rfl
  have e1731 : (s.stackSp - 1896 + 40 + 1691).toNat = (s.stackSp - 1896).toNat + 1731 := by
    rw [toNat_add (by rw [e40]; simp; omega), e40]; rfl
  have m3 : MemAbove s.stackSp.toNat s
      ({ s with stackSp := s.stackSp - 1896 }.writeU8 (s.stackSp - 1896 + 40 + 0) 1) :=
    MemAbove.writeU8 _ _ _ (by rw [u64_add_0, e40]; omega)
  have m4 := MemAbove.memcpy h4 (lo := s.stackSp.toNat) (by rw [e41]; simp; omega)
    (by rw [e41]; simp; omega)
  have m5 := MemAbove.memcpy h5 (lo := s.stackSp.toNat) (by rw [e1065]; simp; omega)
    (by rw [e1065]; simp; omega)
  have m6 := MemAbove.memcpy h6 (lo := s.stackSp.toNat) (by rw [e1731]; omega)
    (by rw [e1731]; omega)
  have w7 := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) h7
  have m7 : MemAbove s.stackSp.toNat s6 s7 := fun x hx =>
    w7.2.2.2.2.2.2.2.2.2 x (fun hs => by unfold inSpanNat at hs; omega)
  have k7 : Keeps s s7 :=
    (((Keeps.writeU8 { s with stackSp := s.stackSp - 1896 } _ _).trans
      (Keeps.memcpy h4)).trans ((Keeps.memcpy h5).trans (Keeps.memcpy h6))).trans
      (Keeps.writeInstruction h7)
  refine ⟨s7, s9, k7, m3.trans (m4.trans (m5.trans (m6.trans m7))), w7.2.2.2.2.1,
    w7.2.2.2.2.2.2.1, w7.2.2.2.2.2.2.2.2.1, h8, ?_⟩
  -- after the CPI: only the read-back writes memory; the final state is the read-back state
  obtain ⟨-, e11⟩ := (require_ok_iff _ _ _ _ _).mp h11
  obtain ⟨e12, -⟩ := keyIs_ok h12
  obtain ⟨-, e13⟩ := (require_ok_iff _ _ _ _ _).mp h13
  obtain ⟨-, e14⟩ := (loadU8_ok_iff _ _ _ _ _).mp h14
  have hs' : s' = s14 := by
    split at h
    · exact ((pure_ok_iff _ _ _ _).mp h).2
    · rw [bind_ok_iff] at h
      obtain ⟨_, _, _, h⟩ := h
      simp at h
  rw [hs', e14, e13, e12, e11]
  unfold getReturnData sysGetReturnData at h10
  dsimp only at h10
  split at h10
  · simp only [SvmStep.ok.injEq] at h10
    obtain ⟨-, rfl⟩ := h10
    exact ⟨rfl, rfl⟩
  · split at h10
    · cases h10
    · simp only [SvmStep.ok.injEq] at h10
      obtain ⟨-, rfl⟩ := h10
      simp only [writeBytes_returnData, writeBytes_returnDataProgramId, and_self]

/-- `cpiPrepare`'s counterpart of `cpiVerify_true_cpi` (976-byte buffer, 898 data bytes), with
    its checks: if `cpiPrepare` returns `true`, the return data right after its CPI had length
    1024 (as a u64) and program id (`pad32`, read as `keyIs` reads it) `VERIFIER_ID`. -/
theorem cpiPrepare_true_cpi (verifier rawPk out : UInt64) (s s' : SvmState)
    (hsp : 976 ≤ s.stackSp.toNat)
    (h : cpiPrepare verifier rawPk out s = .ok true s') :
    ∃ t t', Keeps s t ∧ MemAbove s.stackSp.toNat s t ∧
      t.readU64 (s.stackSp - 976) = AccountView.keyPtr verifier ∧
      t.readU64 (s.stackSp - 976 + 16) = 0 ∧
      t.readU64 (s.stackSp - 976 + 32) = 898 ∧
      sysInvokeSignedC (s.stackSp - 976) 0 0 0 0 t = .ok 0 t' ∧
      UInt64.ofNat t'.returnData.length = 1024 ∧
      wordsLE (pad32 t'.returnDataProgramId) = verifierKey := by
  unfold cpiPrepare at h
  simp only [bind_ok_iff] at h
  obtain ⟨buf, s1, h1, _, s3, h3, _, s4, h4, _, s7, h7, rc, s8, h8, _, s9, h9, n, s10, h10, h⟩ := h
  obtain ⟨hbuf, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp h1
  obtain ⟨-, rfl⟩ := (storeU8_ok_iff _ _ _ _ _ _).mp h3
  obtain ⟨hrc, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h9
  obtain rfl : rc = 0 := beq_iff_eq.mp hrc
  rw [show ((976 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 976 by decide] at hbuf
  subst hbuf
  have hb : (s.stackSp - 976).toNat + 976 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]
    simp only [UInt64.reduceToNat]; omega
  have hlt := s.stackSp.toNat_lt
  have e40 : (s.stackSp - 976 + 40).toNat = (s.stackSp - 976).toNat + 40 :=
    toNat_add (by simp; omega)
  have e41 : (s.stackSp - 976 + 40 + 1).toNat = (s.stackSp - 976).toNat + 41 := by
    rw [toNat_add (by rw [e40]; simp; omega), e40]; rfl
  have e944 : (s.stackSp - 976 + 944).toNat = (s.stackSp - 976).toNat + 944 :=
    toNat_add (by simp; omega)
  have m3 : MemAbove s.stackSp.toNat s
      ({ s with stackSp := s.stackSp - 976 }.writeU8 (s.stackSp - 976 + 40 + 0) 0) :=
    MemAbove.writeU8 _ _ _ (by rw [u64_add_0, e40]; omega)
  have m4 := MemAbove.memcpy h4 (lo := s.stackSp.toNat) (by rw [e41]; simp; omega)
    (by rw [e41]; simp; omega)
  have w7 := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) h7
  have m7 : MemAbove s.stackSp.toNat s4 s7 := fun x hx =>
    w7.2.2.2.2.2.2.2.2.2 x (fun hs => by unfold inSpanNat at hs; omega)
  have k7 : Keeps s s7 :=
    ((Keeps.writeU8 { s with stackSp := s.stackSp - 976 } _ _).trans (Keeps.memcpy h4)).trans
      (Keeps.writeInstruction h7)
  refine ⟨s7, s9, k7, m3.trans (m4.trans m7), w7.2.2.2.2.1, w7.2.2.2.2.2.2.1,
    w7.2.2.2.2.2.2.2.2.1, h8, ?_⟩
  -- after the CPI: `n ≠ 0`, then the `keyIs` and length checks
  split at h
  · exact absurd ((pure_ok_iff _ _ _ _).mp h).1 (by decide)
  · rename_i hn0
    simp only [bind_ok_iff] at h
    obtain ⟨b, s12, h12, _, s13, h13, -⟩ := h
    obtain ⟨rfl, hk⟩ := keyIs_ok h12
    obtain ⟨hbt, -⟩ := (require_ok_iff _ _ _ _ _).mp h13
    simp only [Bool.and_eq_true, beq_iff_eq] at hbt
    unfold getReturnData sysGetReturnData at h10
    dsimp only at h10
    split at h10
    · simp only [SvmStep.ok.injEq] at h10
      obtain ⟨rfl, rfl⟩ := h10
      exfalso; apply hn0
      rename_i hz
      have : s9.returnData.length = 0 := by
        have := beq_iff_eq.mp hz; simp at this; simp [this]
      rw [this]; rfl
    · split at h10
      · cases h10
      · simp only [SvmStep.ok.injEq] at h10
        obtain ⟨rfl, rfl⟩ := h10
        refine ⟨hbt.1, ?_⟩
        rw [← readPubkey_writeBytes32 _ (s.stackSp - 976 + 944) _ (pad32_length _)
          (by rw [e944]; omega)]
        exact hk.mp hbt.2

end VerdictOrigin

open VerifierPin VerdictOrigin in
/-- **Where `cpiVerify`'s `true` comes from (no new assumption).** From any state `s` meeting
    `cpiVerify_pinned`'s hypotheses (the `verifier` account's key is `VERIFIER_ID`, at or above
    the stack pointer; stack room for the 1896-byte buffer): if `cpiVerify` returns `true`, then
    there is a memory `mem`, equal to `s`'s memory at and above `s`'s stack pointer, such that
    `inv`, the invocation `sysInvokeSignedC` decodes from `mem` at `cpiVerify`'s instruction
    address `s.stackSp - 1896` (with no infos and no seeds, as `cpiVerify` calls it), is
    `ToVerifier` (program id `VERIFIER_ID`, no account metas, no account infos, no signer seeds)
    with `1691 + msgLen` data bytes, and the state's return-data handler `s.cpiReturnDataHandler`
    answers `inv` with `some (pid, rdata)` where `rdata`'s first byte is 1, its length is 1 as a
    u64, and `pad32 pid` (the 32 program-id bytes the runtime reports back) is `VERIFIER_ID`'s
    32 bytes. In the proof `mem` is the memory `cpiVerify`'s CPI is made from; the statement
    pins it only at and above the stack pointer and through `inv`'s fields named here (it does
    not state the instruction data bytes).
    The bunker compares the length as a u64 (`sol_get_return_data` returns it as one), so
    `rdata` is `[1]` exactly when it is shorter than 2^64 bytes, which lean-svm's handler need
    not be; `cpiVerify_true_only_if_verifier_answered_one` adds Agave's 1024-byte cap and
    concludes `[1]`.
    lean-svm models the callee's answer as an arbitrary function of (memory, invocation), so
    this says only which answer the bunker accepts, and to which invocation; it says nothing
    about what code runs at `VERIFIER_ID` (`Assumptions.verifier_program_is_falcon_verify`).
    No `CpiReturnDataFromCallee`-style hypothesis is used: `cpiVerify` itself checks the program
    id. -/
theorem cpiVerify_true_verifier_answer (verifier pk sig msg msgLen : UInt64) (s s' : SvmState)
    (hkey : readPubkey s (AccountView.keyPtr verifier) = verifierKey)
    (hlo : s.stackSp.toNat ≤ (AccountView.keyPtr verifier).toNat)
    (hnw : (AccountView.keyPtr verifier).toNat + 32 ≤ 2 ^ 64)
    (hsp : 1896 ≤ s.stackSp.toNat)
    (h : cpiVerify verifier pk sig msg msgLen s = .ok true s') :
    ∃ (mem : UInt64 → UInt8) (pid rdata : List UInt8),
      let inv := decodeCpiInvocation mem (s.stackSp - 1896) 0 0 0 0 s.callerProgramId
        s.txDataAllocated
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → mem x = s.mem x) ∧
      ToVerifier mem inv ∧ inv.dataLen = 1691 + msgLen ∧
      s.cpiReturnDataHandler mem inv = some (pid, rdata) ∧
      rdata.head? = some 1 ∧ UInt64.ofNat rdata.length = 1 ∧
      pad32 pid = pubkeyToBytes verifierKey := by
  obtain ⟨t, t', hk, hm, hpk, hml, hdl, hinv, hrd, hpid⟩ :=
    cpiVerify_true_cpi verifier pk sig msg msgLen s s' hsp h
  obtain ⟨hl, hh, hw⟩ := cpiVerify_true_only_after_checks verifier pk sig msg msgLen s s' hsp h
  rw [hrd] at hl hh
  rw [hpid] at hw
  have spec := sysInvokeSignedC_returnData_spec _ _ _ _ _ t t' hinv
  dsimp only at spec
  rw [hk.1, hk.2.1, hk.2.2] at spec
  obtain ⟨-, hnone, hsome⟩ := spec
  cases hans : s.cpiReturnDataHandler t.mem (decodeCpiInvocation t.mem (s.stackSp - 1896) 0 0 0 0
      s.callerProgramId s.txDataAllocated) with
  | none => rw [(hnone hans).1] at hl; simp at hl
  | some p =>
    obtain ⟨pid, rdata⟩ := p
    by_cases he : rdata = []
    · rw [((hsome pid rdata hans).1 he).1] at hl; simp at hl
    · obtain ⟨e1, e2⟩ := (hsome pid rdata hans).2 he
      rw [e1] at hl hh
      rw [e2] at hw
      refine ⟨t.mem, pid, rdata, fun x hx => hm x hx, ⟨?_, ?_, rfl, rfl⟩, ?_, hans, hh, hl, ?_⟩
      · show memReadPubkey t.mem (memReadU64 t.mem (s.stackSp - 1896)) = verifierKey
        rw [memReadU64_eq_readU64, hpk, memReadPubkey_eq_readPubkey, hm.readPubkey hlo hnw, hkey]
      · show memReadU64 t.mem (s.stackSp - 1896 + 16) = 0
        rw [memReadU64_eq_readU64, hml]
      · show memReadU64 t.mem (s.stackSp - 1896 + 32) = 1691 + msgLen
        rw [memReadU64_eq_readU64, hdl]
      · rw [← hw, pubkeyToBytes_wordsLE _ (pad32_length _)]

open VerifierPin in
/-- **`cpiVerify` returns `true` only if the pinned verifier answered `[1]`.** Under
    `cpiVerify_true_verifier_answer`'s hypotheses and Agave's return-data cap
    (`hmax : Assumptions.ReturnDataWithinMax s.cpiReturnDataHandler`, a runtime rule:
    `sol_set_return_data` rejects more than 1024 bytes): if `cpiVerify` returns `true`, the
    state's return-data handler, asked about `cpiVerify`'s CPI `inv` (decoded from a memory equal
    to `s`'s at and above the stack pointer; `ToVerifier`, `1691 + msgLen` data bytes), answered
    exactly `some (pid, [1])` with `pad32 pid` (the program id the runtime reports) equal to
    `VERIFIER_ID`'s 32 bytes.
    In lean-svm "the callee at `VERIFIER_ID` answered `[1]`" means exactly this handler answer;
    nothing here says what code runs at `VERIFIER_ID`: that is the deployment assumption
    `Assumptions.verifier_program_is_falcon_verify`. -/
theorem cpiVerify_true_only_if_verifier_answered_one (verifier pk sig msg msgLen : UInt64)
    (s s' : SvmState)
    (hkey : readPubkey s (AccountView.keyPtr verifier) = verifierKey)
    (hlo : s.stackSp.toNat ≤ (AccountView.keyPtr verifier).toNat)
    (hnw : (AccountView.keyPtr verifier).toNat + 32 ≤ 2 ^ 64)
    (hsp : 1896 ≤ s.stackSp.toNat)
    (hmax : Assumptions.ReturnDataWithinMax s.cpiReturnDataHandler)
    (h : cpiVerify verifier pk sig msg msgLen s = .ok true s') :
    ∃ (mem : UInt64 → UInt8) (pid : List UInt8),
      let inv := decodeCpiInvocation mem (s.stackSp - 1896) 0 0 0 0 s.callerProgramId
        s.txDataAllocated
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → mem x = s.mem x) ∧
      ToVerifier mem inv ∧ inv.dataLen = 1691 + msgLen ∧
      s.cpiReturnDataHandler mem inv = some (pid, [1]) ∧
      pad32 pid = pubkeyToBytes verifierKey := by
  obtain ⟨mem, pid, rdata, hm, hv, hd, hans, hh, hl, hp⟩ :=
    cpiVerify_true_verifier_answer verifier pk sig msg msgLen s s' hkey hlo hnw hsp h
  have h1 : rdata = [1] := by
    have hle := hmax _ _ _ _ hans
    have : rdata.length = 1 := by
      have := congrArg UInt64.toNat hl
      simp only [UInt64.toNat_ofNat', UInt64.reduceToNat] at this
      rwa [Nat.mod_eq_of_lt (by omega)] at this
    match rdata, this, hh with
    | [x], _, hx => simp at hx; rw [hx]
  subst h1
  exact ⟨mem, pid, hm, hv, hd, hans, hp⟩

open VerifierPin VerdictOrigin in
/-- **`cpiPrepare`'s `true` (a prepared key was accepted) comes from the pinned verifier (no new
    assumption).** From any state `s` meeting `cpiPrepare_pinned`'s hypotheses: if `cpiPrepare`
    returns `true`, then there is a memory `mem`, equal to `s`'s at and above the stack pointer,
    such that `inv`, the invocation decoded from `mem` at `cpiPrepare`'s instruction address
    `s.stackSp - 976`, is `ToVerifier` with 898 data bytes, and `s.cpiReturnDataHandler` answers
    `inv` with `some (pid, rdata)` where `rdata`'s length is 1024 as a u64 (so exactly 1024 bytes
    under `Assumptions.ReturnDataWithinMax`) and `pad32 pid` is `VERIFIER_ID`'s 32 bytes. In the
    proof `mem` is the memory `cpiPrepare`'s CPI is made from.
    It does not state the instruction data bytes, nor that the bytes copied to `out` are `rdata`
    (they are its first 1024 bytes, `sol_get_return_data`, but that is not proved here), and it
    says nothing about what code runs at `VERIFIER_ID`
    (`Assumptions.verifier_program_is_falcon_verify`). -/
theorem cpiPrepare_true_verifier_answer (verifier rawPk out : UInt64) (s s' : SvmState)
    (hkey : readPubkey s (AccountView.keyPtr verifier) = verifierKey)
    (hlo : s.stackSp.toNat ≤ (AccountView.keyPtr verifier).toNat)
    (hnw : (AccountView.keyPtr verifier).toNat + 32 ≤ 2 ^ 64)
    (hsp : 976 ≤ s.stackSp.toNat)
    (h : cpiPrepare verifier rawPk out s = .ok true s') :
    ∃ (mem : UInt64 → UInt8) (pid rdata : List UInt8),
      let inv := decodeCpiInvocation mem (s.stackSp - 976) 0 0 0 0 s.callerProgramId
        s.txDataAllocated
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → mem x = s.mem x) ∧
      ToVerifier mem inv ∧ inv.dataLen = 898 ∧
      s.cpiReturnDataHandler mem inv = some (pid, rdata) ∧
      UInt64.ofNat rdata.length = 1024 ∧
      pad32 pid = pubkeyToBytes verifierKey := by
  obtain ⟨t, t', hk, hm, hpk, hml, hdl, hinv, hl, hw⟩ :=
    cpiPrepare_true_cpi verifier rawPk out s s' hsp h
  have spec := sysInvokeSignedC_returnData_spec _ _ _ _ _ t t' hinv
  dsimp only at spec
  rw [hk.1, hk.2.1, hk.2.2] at spec
  obtain ⟨-, hnone, hsome⟩ := spec
  cases hans : s.cpiReturnDataHandler t.mem (decodeCpiInvocation t.mem (s.stackSp - 976) 0 0 0 0
      s.callerProgramId s.txDataAllocated) with
  | none => rw [(hnone hans).1] at hl; simp at hl
  | some p =>
    obtain ⟨pid, rdata⟩ := p
    by_cases he : rdata = []
    · rw [((hsome pid rdata hans).1 he).1] at hl; simp at hl
    · obtain ⟨e1, e2⟩ := (hsome pid rdata hans).2 he
      rw [e1] at hl
      rw [e2] at hw
      refine ⟨t.mem, pid, rdata, fun x hx => hm x hx, ⟨?_, ?_, rfl, rfl⟩, ?_, hans, hl, ?_⟩
      · show memReadPubkey t.mem (memReadU64 t.mem (s.stackSp - 976)) = verifierKey
        rw [memReadU64_eq_readU64, hpk, memReadPubkey_eq_readPubkey, hm.readPubkey hlo hnw, hkey]
      · show memReadU64 t.mem (s.stackSp - 976 + 16) = 0
        rw [memReadU64_eq_readU64, hml]
      · show memReadU64 t.mem (s.stackSp - 976 + 32) = 898
        rw [memReadU64_eq_readU64, hdl]
      · rw [← hw, pubkeyToBytes_wordsLE _ (pad32_length _)]

end LeanBunker.Proofs
