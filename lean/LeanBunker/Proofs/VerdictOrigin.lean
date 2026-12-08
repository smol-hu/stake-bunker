/-
  LeanBunker.Proofs.VerdictOrigin — where `cpiVerify`'s `true` comes from. Since lean-svm d27a8bf
  a successful CPI replaces the return data with the callee model's answer, the state's
  `cpiReturnDataHandler` (`sysInvokeSignedC_returnData_spec`).

  `cpiVerify` is `cpiVerifyPre >>= cpiVerifyPost` (`cpiVerify_factors_at_cpi`), and
  `cpiVerifyPost` starts with the CPI. So the state `t` with
  `cpiVerifyPre … s = .ok (s.stackSp - 1896) t` is the state `cpiVerify`'s CPI is made from, and
  `inv` (decoded from `t` exactly as `sysInvokeSignedC` decodes it) is that CPI's invocation.
  This module proves, under `cpiVerify_pinned`'s hypotheses: if `cpiVerify` returns `true`, then
  `inv` is `ToVerifier` with data length `1691 + msgLen`, its data bytes are the Verify tag 1
  and the key, signature and message `cpiVerify` was given (under the premise that those lie at
  or above the stack pointer, `VerifyInputsAbove`: discharged for `Vote.verifySlot` by
  `verifySlot_ok_only_if_verifier_answered_one` (hence `approve`, `propose`); still a premise of
  the generic `cpiVerify` theorems; `executeWithSigs` uses verifySlot per entry, but no
  loop-level statement is proved), and the return-data handler answered `inv` with a program id
  whose 32 reported bytes (`pad32`) are `VERIFIER_ID`'s and data starting with byte 1 whose
  length is 1 as a u64; with Agave's 1024-byte return-data cap
  (`Assumptions.ReturnDataWithinMax`) the data is exactly `[1]`.
  Likewise for `cpiPrepare` (Prepare tag 0 and the raw key; 1024 bytes of data).
  What code runs at `VERIFIER_ID` is outside lean-svm's model and stays the deployment assumption
  `Assumptions.verifier_program_is_falcon_verify`.
-/
import LeanBunker.Proofs.CpiRequest
import LeanBunker.Proofs.Assumptions

open LeanSVM LeanSVM.Verify

namespace LeanBunker.Proofs

open Lib

namespace VerdictOrigin

open VerifierPin

/-! #### From the CPI on -/

/-- If `cpiVerifyPost buf` returns `true` from `t`, its CPI returned 0 and the final state's
    return data is the return data right after the CPI. -/
theorem cpiVerifyPost_true {buf : UInt64} {t s' : SvmState}
    (h : cpiVerifyPost buf t = .ok true s') :
    ∃ t', sysInvokeSignedC buf 0 0 0 0 t = .ok 0 t' ∧
      s'.returnData = t'.returnData ∧ s'.returnDataProgramId = t'.returnDataProgramId := by
  unfold cpiVerifyPost at h
  simp only [bind_ok_iff] at h
  obtain ⟨rc, s8, h8, _, s9, h9, n, s10, h10, _, s11, h11, b, s12, h12, _, s13, h13, v, s14, h14,
    h⟩ := h
  obtain ⟨hrc, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h9
  obtain rfl : rc = 0 := beq_iff_eq.mp hrc
  refine ⟨_, h8, ?_⟩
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

/-- If `cpiPreparePost out buf` returns `true` from `t`, its CPI returned 0 and the return data
    right after it had length 1024 (as a u64) and program id (`pad32`, read as `keyIs` reads
    it) `VERIFIER_ID`. -/
theorem cpiPreparePost_true {out buf : UInt64} {t s' : SvmState}
    (hw : (buf + 944).toNat + 32 ≤ 2 ^ 64)
    (h : cpiPreparePost out buf t = .ok true s') :
    ∃ t', sysInvokeSignedC buf 0 0 0 0 t = .ok 0 t' ∧
      UInt64.ofNat t'.returnData.length = 1024 ∧
      wordsLE (pad32 t'.returnDataProgramId) = verifierKey := by
  unfold cpiPreparePost at h
  simp only [bind_ok_iff] at h
  obtain ⟨rc, s8, h8, _, s9, h9, n, s10, h10, h⟩ := h
  obtain ⟨hrc, rfl⟩ := (require_ok_iff _ _ _ _ _).mp h9
  obtain rfl : rc = 0 := beq_iff_eq.mp hrc
  refine ⟨_, h8, ?_⟩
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
        rw [← readPubkey_writeBytes32 _ (buf + 944) _ (pad32_length _) hw]
        exact hk.mp hbt.2

/-- A successful CPI that left non-empty return data got it from the return-data handler's
    answer to the invocation it decoded (`sysInvokeSignedC_returnData_spec`). -/
theorem invoke_answer {ix : UInt64} {t t' : SvmState}
    (hinv : sysInvokeSignedC ix 0 0 0 0 t = .ok 0 t') (hne : t'.returnData ≠ []) :
    ∃ pid, t.cpiReturnDataHandler t.mem
        (decodeCpiInvocation t.mem ix 0 0 0 0 t.callerProgramId t.txDataAllocated) =
        some (pid, t'.returnData) ∧ t'.returnDataProgramId = pid := by
  have spec := sysInvokeSignedC_returnData_spec _ _ _ _ _ t t' hinv
  dsimp only at spec
  obtain ⟨-, hnone, hsome⟩ := spec
  cases hans : t.cpiReturnDataHandler t.mem
      (decodeCpiInvocation t.mem ix 0 0 0 0 t.callerProgramId t.txDataAllocated) with
  | none => exact absurd (hnone hans).1 hne
  | some p =>
    obtain ⟨pid, rdata⟩ := p
    by_cases he : rdata = []
    · exact absurd ((hsome pid rdata hans).1 he).1 hne
    · obtain ⟨e1, e2⟩ := (hsome pid rdata hans).2 he
      exact ⟨pid, by rw [e1], e2⟩

/-- `pad32 pid = VERIFIER_ID's bytes` means `pid` has at least 32 bytes and starts with
    `VERIFIER_ID`'s (a shorter list pads with 0, and `VERIFIER_ID`'s last byte is `0x86`). -/
theorem pad32_eq_verifier {pid : List UInt8} (h : pad32 pid = pubkeyToBytes verifierKey) :
    32 ≤ pid.length ∧ pid.take 32 = pubkeyToBytes verifierKey := by
  have hr : (pubkeyToBytes verifierKey).getLast? = some 0x86 := by decide
  unfold pad32 at h
  by_cases hl : 32 ≤ pid.length
  · rw [Nat.sub_eq_zero_of_le hl, List.replicate_zero, List.append_nil] at h
    exact ⟨hl, h⟩
  · exfalso
    rw [← h, List.getLast?_append, List.getLast?_replicate] at hr
    simp [show 32 - pid.length ≠ 0 by omega] at hr

end VerdictOrigin

open VerifierPin VerdictOrigin in
/-- **Where `cpiVerify`'s `true` comes from (no new assumption).** From any state `s` meeting
    `cpiVerify_pinned`'s hypotheses (the `verifier` account's key is `VERIFIER_ID`, at or above
    the stack pointer; stack room for the 1896-byte buffer): if `cpiVerify` returns `true`, then
    with `t` the state `cpiVerifyPre` leaves (the state `cpiVerify`'s CPI is made from, by
    `cpiVerify_factors_at_cpi`; the prefix is deterministic, so `t` is unique) and `inv` the
    invocation that CPI decodes from `t`:
    * `inv` is `ToVerifier` (program id `VERIFIER_ID`, no account metas, no account infos, no
      signer seeds), and its data length is `1691 + msgLen`;
    * when `pk`, `sig` and `msg` lie at or above `s`'s stack pointer (`VerifyInputsAbove`), the
      data bytes of `inv` are exactly the Verify tag 1, the 1024 bytes at `pk`, the 666 bytes at
      `sig` and the `msgLen` bytes at `msg` in `s`. `VerifyInputsAbove` is a premise of this
      conjunct only: discharged for `Vote.verifySlot` by
      `verifySlot_ok_only_if_verifier_answered_one` (hence `approve`, `propose`); still a
      premise of this generic theorem; `executeWithSigs` uses verifySlot per entry, but no
      loop-level statement is proved;
    * the return-data handler (`t`'s, which is `s`'s) answered `inv` with `some (pid, rdata)`,
      `rdata`'s first byte 1 and its length 1 as a u64, and `pad32 pid` (the 32 program-id bytes
      the runtime reports back) `VERIFIER_ID`'s 32 bytes. In the model that makes `pid` a list of
      at least 32 bytes starting with `VERIFIER_ID`'s (`pad32_eq_verifier`); Agave program ids
      are always exactly 32 bytes.
    The bunker compares the length as a u64 (`sol_get_return_data` returns it as one), so
    `rdata` is `[1]` exactly when it is shorter than 2^64 bytes, which lean-svm's handler need
    not be; `cpiVerify_true_only_if_verifier_answered_one` adds Agave's 1024-byte cap and
    concludes `[1]`.
    lean-svm models the callee's answer as an arbitrary function of (memory, invocation), so
    this says only which answer the bunker accepts, and to which request; it says nothing about
    what code runs at `VERIFIER_ID` (`Assumptions.verifier_program_is_falcon_verify`). No
    `CpiReturnDataFromCallee`-style hypothesis is used: `cpiVerify` itself checks the program
    id. -/
theorem cpiVerify_true_verifier_answer (verifier pk sig msg msgLen : UInt64) (s s' : SvmState)
    (hkey : readPubkey s (AccountView.keyPtr verifier) = verifierKey)
    (hlo : s.stackSp.toNat ≤ (AccountView.keyPtr verifier).toNat)
    (hnw : (AccountView.keyPtr verifier).toNat + 32 ≤ 2 ^ 64)
    (hsp : 1896 ≤ s.stackSp.toNat)
    (h : cpiVerify verifier pk sig msg msgLen s = .ok true s') :
    ∃ (t : SvmState) (pid rdata : List UInt8),
      cpiVerifyPre verifier pk sig msg msgLen s = .ok (s.stackSp - 1896) t ∧
      let inv := decodeCpiInvocation t.mem (s.stackSp - 1896) 0 0 0 0 t.callerProgramId
        t.txDataAllocated
      ToVerifier t.mem inv ∧ inv.dataLen = 1691 + msgLen ∧
      (VerifyInputsAbove s pk sig msg msgLen →
        memReadBytes t.mem inv.dataPtr inv.dataLen.toNat =
          1 :: (memReadBytes s.mem pk 1024 ++ memReadBytes s.mem sig 666 ++
            memReadBytes s.mem msg msgLen.toNat)) ∧
      t.cpiReturnDataHandler = s.cpiReturnDataHandler ∧
      t.cpiReturnDataHandler t.mem inv = some (pid, rdata) ∧
      rdata.head? = some 1 ∧ UInt64.ofNat rdata.length = 1 ∧
      pad32 pid = pubkeyToBytes verifierKey := by
  have h0 := h
  rw [cpiVerify_factors_at_cpi, bind_ok_iff] at h
  obtain ⟨buf, t, hpre, hpost⟩ := h
  obtain ⟨rfl, hk, hm, hpk, hml, hdp, hdl, hlen, hdata⟩ := cpiVerifyPre_ok hsp hpre
  obtain ⟨t', hinv, hrd, hpid⟩ := cpiVerifyPost_true hpost
  obtain ⟨hl, hh, hw⟩ := cpiVerify_true_only_after_checks verifier pk sig msg msgLen s s' hsp h0
  rw [hrd] at hl hh
  rw [hpid] at hw
  have hne : t'.returnData ≠ [] := fun e => by rw [e] at hl; simp at hl
  obtain ⟨pid, hans, hpid'⟩ := invoke_answer hinv hne
  rw [hpid'] at hw
  refine ⟨t, pid, t'.returnData, hpre, ⟨?_, ?_, rfl, rfl⟩, ?_, ?_, hk.1, hans, hh, hl, ?_⟩
  · show memReadPubkey t.mem (memReadU64 t.mem (s.stackSp - 1896)) = verifierKey
    rw [memReadU64_eq_readU64, hpk, memReadPubkey_eq_readPubkey, hm.readPubkey hlo hnw, hkey]
  · show memReadU64 t.mem (s.stackSp - 1896 + 16) = 0
    rw [memReadU64_eq_readU64, hml]
  · show memReadU64 t.mem (s.stackSp - 1896 + 32) = 1691 + msgLen
    rw [memReadU64_eq_readU64, hdl]
  · intro hin
    show memReadBytes t.mem (memReadU64 t.mem (s.stackSp - 1896 + 24))
      (memReadU64 t.mem (s.stackSp - 1896 + 32)).toNat = _
    rw [memReadU64_eq_readU64, memReadU64_eq_readU64, hdp, hdl,
      toNat_add (by simp only [UInt64.reduceToNat]; omega)]
    exact hdata hin
  · rw [← hw, pubkeyToBytes_wordsLE _ (pad32_length _)]

open VerifierPin in
/-- **`cpiVerify` returns `true` only if the pinned verifier answered `[1]` to our request.**
    Under `cpiVerify_true_verifier_answer`'s hypotheses and Agave's return-data cap
    (`hmax : Assumptions.ReturnDataWithinMax s.cpiReturnDataHandler`, a runtime rule:
    `sol_set_return_data` rejects more than 1024 bytes): if `cpiVerify` returns `true`, then for
    the state `t` its CPI is made from (`cpiVerifyPre`'s, `cpiVerify_factors_at_cpi`) and that
    CPI's invocation `inv`: `inv` is `ToVerifier` with data length `1691 + msgLen`; its data
    bytes are the Verify tag 1 and the key, signature and message `cpiVerify` was given, under
    the premise `VerifyInputsAbove` that those lie at or above the stack pointer (a premise of
    that conjunct: discharged for `Vote.verifySlot` by
    `verifySlot_ok_only_if_verifier_answered_one` (hence `approve`, `propose`); still a premise
    of this generic theorem; `executeWithSigs` uses verifySlot per entry, but no loop-level
    statement is proved); and the return-data handler answered `inv` with exactly
    `some (pid, [1])`, `pad32 pid` (the program id the runtime reports) being `VERIFIER_ID`'s
    32 bytes (see `cpiVerify_true_verifier_answer` on `pid`'s length).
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
    ∃ (t : SvmState) (pid : List UInt8),
      cpiVerifyPre verifier pk sig msg msgLen s = .ok (s.stackSp - 1896) t ∧
      let inv := decodeCpiInvocation t.mem (s.stackSp - 1896) 0 0 0 0 t.callerProgramId
        t.txDataAllocated
      ToVerifier t.mem inv ∧ inv.dataLen = 1691 + msgLen ∧
      (VerifyInputsAbove s pk sig msg msgLen →
        memReadBytes t.mem inv.dataPtr inv.dataLen.toNat =
          1 :: (memReadBytes s.mem pk 1024 ++ memReadBytes s.mem sig 666 ++
            memReadBytes s.mem msg msgLen.toNat)) ∧
      t.cpiReturnDataHandler = s.cpiReturnDataHandler ∧
      t.cpiReturnDataHandler t.mem inv = some (pid, [1]) ∧
      pad32 pid = pubkeyToBytes verifierKey := by
  obtain ⟨t, pid, rdata, hpre, hv, hdl, hd, hk, hans, hh, hl, hp⟩ :=
    cpiVerify_true_verifier_answer verifier pk sig msg msgLen s s' hkey hlo hnw hsp h
  have h1 : rdata = [1] := by
    have hle := hmax _ _ _ _ (hk ▸ hans)
    have : rdata.length = 1 := by
      have := congrArg UInt64.toNat hl
      simp only [UInt64.toNat_ofNat', UInt64.reduceToNat] at this
      rwa [Nat.mod_eq_of_lt (by omega)] at this
    match rdata, this, hh with
    | [x], _, hx => simp at hx; rw [hx]
  subst h1
  exact ⟨t, pid, hpre, hv, hdl, hd, hk, hans, hp⟩

open VerifierPin VerdictOrigin in
/-- **`cpiPrepare`'s `true` (a prepared key was accepted) comes from the pinned verifier's
    answer to our request (no new assumption).** From any state `s` meeting `cpiPrepare_pinned`'s
    hypotheses: if `cpiPrepare` returns `true`, then for the state `t` its CPI is made from
    (`cpiPreparePre`'s, `cpiPrepare_factors_at_cpi`) and that CPI's invocation `inv`: `inv` is
    `ToVerifier` with data length 898; its data bytes are the Prepare tag 0 and the 897 bytes at
    `rawPk` in `s`, under the premise `PrepareInputAbove` that those lie at or above the stack
    pointer (a premise of that conjunct, NOT proved at the call site: `Setup.installKey`, used by
    `addKey` and by the ReplaceKey action of `execute` / `executeWithSigs`); and the return-data
    handler answered `inv` with `some (pid, rdata)`, `rdata`'s length 1024 as a u64 (so exactly
    1024 bytes under `Assumptions.ReturnDataWithinMax`) and `pad32 pid` `VERIFIER_ID`'s 32 bytes.
    It does not state that the bytes copied to `out` are `rdata` (they are its first 1024 bytes,
    `sol_get_return_data`, but that is not proved here), and it says nothing about what code
    runs at `VERIFIER_ID` (`Assumptions.verifier_program_is_falcon_verify`). -/
theorem cpiPrepare_true_verifier_answer (verifier rawPk out : UInt64) (s s' : SvmState)
    (hkey : readPubkey s (AccountView.keyPtr verifier) = verifierKey)
    (hlo : s.stackSp.toNat ≤ (AccountView.keyPtr verifier).toNat)
    (hnw : (AccountView.keyPtr verifier).toNat + 32 ≤ 2 ^ 64)
    (hsp : 976 ≤ s.stackSp.toNat)
    (h : cpiPrepare verifier rawPk out s = .ok true s') :
    ∃ (t : SvmState) (pid rdata : List UInt8),
      cpiPreparePre verifier rawPk s = .ok (s.stackSp - 976) t ∧
      let inv := decodeCpiInvocation t.mem (s.stackSp - 976) 0 0 0 0 t.callerProgramId
        t.txDataAllocated
      ToVerifier t.mem inv ∧ inv.dataLen = 898 ∧
      (PrepareInputAbove s rawPk →
        memReadBytes t.mem inv.dataPtr inv.dataLen.toNat = 0 :: memReadBytes s.mem rawPk 897) ∧
      t.cpiReturnDataHandler = s.cpiReturnDataHandler ∧
      t.cpiReturnDataHandler t.mem inv = some (pid, rdata) ∧
      UInt64.ofNat rdata.length = 1024 ∧
      pad32 pid = pubkeyToBytes verifierKey := by
  rw [cpiPrepare_factors_at_cpi, bind_ok_iff] at h
  obtain ⟨buf, t, hpre, hpost⟩ := h
  obtain ⟨rfl, hk, hm, hpk, hml, hdp, hdl, hdata⟩ := cpiPreparePre_ok hsp hpre
  have hlt := s.stackSp.toNat_lt
  have hb : (s.stackSp - 976).toNat + 976 = s.stackSp.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using hsp))]
    simp only [UInt64.reduceToNat]; omega
  obtain ⟨t', hinv, hl, hw⟩ :=
    cpiPreparePost_true (by rw [toNat_add (by simp; omega)]; simp only [UInt64.reduceToNat]; omega)
      hpost
  have hne : t'.returnData ≠ [] := fun e => by rw [e] at hl; simp at hl
  obtain ⟨pid, hans, hpid'⟩ := invoke_answer hinv hne
  rw [hpid'] at hw
  refine ⟨t, pid, t'.returnData, hpre, ⟨?_, ?_, rfl, rfl⟩, ?_, ?_, hk.1, hans, hl, ?_⟩
  · show memReadPubkey t.mem (memReadU64 t.mem (s.stackSp - 976)) = verifierKey
    rw [memReadU64_eq_readU64, hpk, memReadPubkey_eq_readPubkey, hm.readPubkey hlo hnw, hkey]
  · show memReadU64 t.mem (s.stackSp - 976 + 16) = 0
    rw [memReadU64_eq_readU64, hml]
  · show memReadU64 t.mem (s.stackSp - 976 + 32) = 898
    rw [memReadU64_eq_readU64, hdl]
  · intro hin
    show memReadBytes t.mem (memReadU64 t.mem (s.stackSp - 976 + 24))
      (memReadU64 t.mem (s.stackSp - 976 + 32)).toNat = _
    rw [memReadU64_eq_readU64, memReadU64_eq_readU64, hdp, hdl]
    exact hdata hin
  · rw [← hw, pubkeyToBytes_wordsLE _ (pad32_length _)]

end LeanBunker.Proofs
