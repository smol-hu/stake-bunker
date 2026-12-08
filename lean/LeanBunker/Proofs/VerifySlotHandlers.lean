/-
  LeanBunker.Proofs.VerifySlotHandlers — `verifySlot_ok_only_if_verifier_answered_one` lifted to
  the handlers that call it once: `Vote.approve` and `Vote.propose`. The request is named from
  the handler's own inputs in the state it starts in.
  `Execute.executeWithSigs` also sends each signature entry through `verifySlot` (in its
  `verifyEntries` loop), and `verifySlot_ok_only_if_verifier_answered_one` applies to each such
  call, but no loop-level statement (every entry's request and answer, against the state
  `executeWithSigs` starts in) is proved here.
-/
import LeanBunker.Proofs.VerifySlot
import LeanBunker.Proofs.Frames

open LeanSVM LeanSVM.Verify

namespace LeanBunker.Proofs

open Lib

namespace VerifySlot

open VerifierPin VerdictOrigin

/-! #### `KeepsM m`: a successful run keeps the fields a CPI decodes with or answers from -/

/-- Every successful run of `m` ends with `Keeps` of its start state (return-data handler,
    caller program id, transaction allocation). -/
def KeepsM {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', m s = .ok a s' → Keeps s s'

theorem KeepsM.of_pureM {α : Type} {m : SolanaM α} (hp : PureM m) : KeepsM m :=
  fun _ _ _ h => by rw [hp _ _ _ h]; exact ⟨rfl, rfl, rfl⟩

theorem KeepsM.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : KeepsM m)
    (hf : ∀ a, KeepsM (f a)) : KeepsM (m >>= f) := fun s b s' h => by
  rw [bind_ok_iff] at h
  obtain ⟨a, s1, h1, h2⟩ := h
  exact (hm _ _ _ h1).trans (hf a _ _ _ h2)

theorem KeepsM.ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α} (ht : KeepsM t)
    (he : KeepsM e) : KeepsM (if c then t else e) := by
  split
  · exact ht
  · exact he

theorem KeepsM.storeU8 (p o : UInt64) (v : UInt8) : KeepsM (LeanSVM.storeU8 p o v) :=
  fun _ _ _ h => by rw [storeU8_ok_iff] at h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem KeepsM.storeU16 (p o : UInt64) (v : UInt16) : KeepsM (LeanSVM.storeU16 p o v) :=
  fun _ _ _ h => by rw [storeU16_ok_iff] at h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem KeepsM.storeU32 (p o : UInt64) (v : UInt32) : KeepsM (LeanSVM.storeU32 p o v) :=
  fun _ _ _ h => by rw [storeU32_ok_iff] at h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem KeepsM.storeU64 (p o v : UInt64) : KeepsM (LeanSVM.storeU64 p o v) :=
  fun _ _ _ h => by rw [storeU64_ok_iff] at h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem KeepsM.stackAlloc (n : UInt64) : KeepsM (LeanSVM.stackAlloc n) :=
  fun _ _ _ h => by obtain ⟨-, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp h; exact ⟨rfl, rfl, rfl⟩

theorem Keeps.writeBytes (s : SvmState) (a : UInt64) (bs : List UInt8) :
    Keeps s (s.writeBytes a bs) := by
  induction bs generalizing s a with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons b bs ih => exact (Keeps.writeU8 s a b).trans (ih _ _)

theorem KeepsM.createProgramAddress (sp sl pid out : UInt64) :
    KeepsM (LeanSVM.createProgramAddress sp sl pid out) := fun s a s' h => by
  unfold LeanSVM.createProgramAddress sysCreateProgramAddress at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · split at h
    · cases h
    · split at h
      · cases h; exact ⟨rfl, rfl, rfl⟩
      · dsimp only at h
        split at h
        · cases h; exact Keeps.writeBytes _ _ _
        · cases h; exact ⟨rfl, rfl, rfl⟩

/-- `KeepsM` for straight-line `do` code over the leaves above. -/
local macro "kpm" : tactic => `(tactic| repeat' (first
  | (with_reducible intro _)
  | (with_reducible apply KeepsM.bind)
  | (with_reducible apply KeepsM.ite)
  | (with_reducible exact KeepsM.storeU8 _ _ _)
  | (with_reducible exact KeepsM.storeU16 _ _ _)
  | (with_reducible exact KeepsM.storeU32 _ _ _)
  | (with_reducible exact KeepsM.storeU64 _ _ _)
  | (with_reducible exact KeepsM.stackAlloc _)
  | (with_reducible exact KeepsM.createProgramAddress _ _ _ _)
  | (with_reducible exact KeepsM.of_pureM (PureM.loadU8 _ _))
  | (with_reducible exact KeepsM.of_pureM (PureM.loadU64 _ _))
  | (with_reducible exact KeepsM.of_pureM (PureM.rawLoadU8 _))
  | (with_reducible exact KeepsM.of_pureM (PureM.rawLoadU64 _))
  | (with_reducible exact KeepsM.of_pureM (PureM.pubkeyEq _ _))
  | (with_reducible exact KeepsM.of_pureM (PureM.isWritable _))
  | (with_reducible exact KeepsM.of_pureM (PureM.dataLen _))
  | (with_reducible exact KeepsM.of_pureM (PureM.pure _))
  | (with_reducible exact KeepsM.of_pureM (PureM.fail _))
  | (with_reducible exact KeepsM.of_pureM (PureM.require _ _))
  | (with_reducible exact KeepsM.of_pureM (Frames.bfail_pureM _))
  | split
  | (dsimp only)))

theorem checkVoting_keeps (acc progId : UInt64) : KeepsM (Vote.checkVoting acc progId) := by
  unfold Vote.checkVoting checkBunker writeBunkerSigner CPI.writePdaSignerSeeds4
  kpm

theorem checkKeyIndex_ok {d : Ptr} {index : UInt8} {s s' : SvmState} {u : Unit}
    (h : Vote.checkKeyIndex d index s = .ok u s') : s' = s ∧ index < 3 := by
  have hp : PureM (Vote.checkKeyIndex d index) := by unfold Vote.checkKeyIndex; pm
  refine ⟨hp _ _ _ h, ?_⟩
  unfold Vote.checkKeyIndex at h
  split at h
  · simp [bind_ok_iff, LeanBunker.fail, SolanaM.fail] at h
  · rename_i hlt
    apply UInt8.lt_iff_toNat_lt.mpr
    simp only [MAX_KEYS, ge_iff_le, UInt64.le_iff_toNat_le, UInt8.toNat_toUInt64,
      UInt64.reduceToNat, Nat.not_le] at hlt
    simpa using hlt

theorem bfail_bind_ne {α β : Type} {e : BunkerError} {f : α → SolanaM β} {s s' : SvmState}
    {b : β} : ¬ (LeanBunker.fail e >>= f) s = .ok b s' := by
  intro h
  rw [bind_ok_iff] at h
  obtain ⟨_, _, h, _⟩ := h
  cases h

/-- The prefix `approve` and `propose` share, up to `checkVoting`: two `require`s, the two view
    loads, `checkVerifier` and `checkVoting`. On success the views are `s`'s, the verifier key is
    `VERIFIER_ID`, `checkVoting` ran from `s` itself, and its end state `s6` has a stack pointer
    at most 120 below `s`'s, the bytes of `s` at or above `s.stackSp` and `s`'s CPI fields. -/
theorem vote_prefix {views progId : UInt64} {c1 c2 : Bool} {e1 e2 bunker verifier : UInt64}
    {s s1 s2 s3 s4 s5 s6 : SvmState} {u1 u2 u5 u6 : Unit} (hsp : 120 ≤ s.stackSp.toNat)
    (h1 : SolanaM.require c1 e1 s = .ok u1 s1) (h2 : SolanaM.require c2 e2 s1 = .ok u2 s2)
    (h3 : loadU64 views 0 s2 = .ok bunker s3) (h4 : loadU64 views 8 s3 = .ok verifier s4)
    (h5 : checkVerifier verifier s4 = .ok u5 s5)
    (h6 : Vote.checkVoting bunker progId s5 = .ok u6 s6) :
    bunker = s.readU64 views ∧ verifier = s.readU64 (views + 8) ∧
      readPubkey s (AccountView.keyPtr verifier) = verifierKey ∧
      Vote.checkVoting bunker progId s = .ok () s6 ∧
      s6.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s6.stackSp.toNat + 120 ∧
      MemAbove s.stackSp.toNat s s6 ∧ Keeps s s6 := by
  obtain ⟨-, hs1⟩ := (require_ok_iff _ _ _ _ _).mp h1
  subst s1
  obtain ⟨-, hs2⟩ := (require_ok_iff _ _ _ _ _).mp h2
  subst s2
  obtain ⟨hb, hs3⟩ := (loadU64_ok_iff _ _ _ _ _).mp h3
  subst s3
  rw [u64_add_0] at hb
  subst bunker
  obtain ⟨hv, hs4⟩ := (loadU64_ok_iff _ _ _ _ _).mp h4
  subst s4 verifier
  obtain ⟨hs5, hkey⟩ := checkVerifier_ok h5
  subst s5
  obtain ⟨-, -, l6, u6, m6⟩ := Frames.Frame.checkVoting (fun _ => False) _ _ _ _ _ hsp h6
  exact ⟨rfl, rfl, hkey, h6, by simpa using l6, by simpa using u6, fun x hx => m6 x hx id,
    checkVoting_keeps _ _ _ _ _ h6⟩

end VerifySlot

open VerifierPin VerdictOrigin VerifySlot in
/-- The conclusion of `verifySlot_ok_only_if_verifier_answered_one` for a `verifySlot` call
    from `sv`, restated against the state `s` the calling handler started in. `sv` has a stack
    pointer at most 120 bytes below `s`'s, the same bytes as `s` at or above `s.stackSp`
    (`MemAbove`) and `s`'s CPI fields (`Keeps`). From `sv`, the approval-message write and the
    `cpiVerifyPre` prefix (the first steps `verifySlot` runs, both deterministic) give states `sm`
    and `t`, and for `inv`, the invocation decoded from `t`: `inv` is `ToVerifier` with data
    length `1691 + 119`, and its data is exactly the Verify tag 1, the 1024 bytes of key slot
    `index` of `bunker`, the 666 bytes at `sig`, and `approvalMessageBytes` of the 32 bytes at
    `progId`, `bunker`'s 32 key bytes, `bunker`'s nonce and the 32 bytes at `hash`, ALL READ IN
    `s`. The return-data handler (`s`'s) answered `inv` with exactly `some (pid, [1])`, and
    `pad32 pid` is `VERIFIER_ID`'s 32 bytes. -/
def VerifierAnsweredOne (s sv : SvmState) (bunker verifier : AccountView) (progId : Ptr)
    (index : UInt8) (hash sig : Ptr) : Prop :=
  sv.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ sv.stackSp.toNat + 120 ∧
  MemAbove s.stackSp.toNat s sv ∧ Keeps s sv ∧
  ∃ (sm t : SvmState) (pid : List UInt8),
    Message.writeApprovalMessage (sv.stackSp - 120) progId (AccountView.keyPtr bunker)
        (s.readU64 (AccountView.dataPtr bunker + OFF_NONCE)) hash
        { sv with stackSp := sv.stackSp - 120 } = .ok () sm ∧
    cpiVerifyPre verifier (AccountView.dataPtr bunker + OFF_KEYS + index.toUInt64 * KEY_LEN)
        sig (sv.stackSp - 120) Message.APPROVAL_MSG_LEN sm = .ok (sv.stackSp - 120 - 1896) t ∧
    let inv := decodeCpiInvocation t.mem (sv.stackSp - 120 - 1896) 0 0 0 0 t.callerProgramId
      t.txDataAllocated
    ToVerifier t.mem inv ∧ inv.dataLen = 1691 + Message.APPROVAL_MSG_LEN ∧
    memReadBytes t.mem inv.dataPtr inv.dataLen.toNat =
      1 :: (memReadBytes s.mem (AccountView.dataPtr bunker + OFF_KEYS + index.toUInt64 * KEY_LEN)
          1024 ++
        memReadBytes s.mem sig 666 ++
        approvalMessageBytes (memReadBytes s.mem progId 32)
          (memReadBytes s.mem (AccountView.keyPtr bunker) 32)
          (s.readU64 (AccountView.dataPtr bunker + OFF_NONCE)) (memReadBytes s.mem hash 32)) ∧
    t.cpiReturnDataHandler = s.cpiReturnDataHandler ∧
    t.cpiReturnDataHandler t.mem inv = some (pid, [1]) ∧
    pad32 pid = pubkeyToBytes verifierKey

namespace VerifySlot

open VerifierPin VerdictOrigin

/-- `verifySlot_ok_only_if_verifier_answered_one` from a state `sv` reached from `s` by code that
    lowered the stack pointer by at most 120, changed nothing at or above `s.stackSp` and kept
    the CPI fields, with every input above `s.stackSp`. -/
theorem verifySlot_lift {bunker verifier : AccountView} {progId : Ptr} {index : UInt8}
    {hash sig : Ptr} {s sv sv' : SvmState}
    (hsp : 2136 ≤ s.stackSp.toNat)
    (l : sv.stackSp.toNat ≤ s.stackSp.toNat) (u : s.stackSp.toNat ≤ sv.stackSp.toNat + 120)
    (M : MemAbove s.stackSp.toNat s sv) (k : Keeps s sv)
    (hbk : s.stackSp.toNat ≤ (AccountView.keyPtr bunker).toNat)
    (hbkw : (AccountView.keyPtr bunker).toNat + 32 ≤ 2 ^ 64)
    (hd : s.stackSp.toNat ≤ (AccountView.dataPtr bunker).toNat)
    (hdw : (AccountView.dataPtr bunker).toNat + 3192 ≤ 2 ^ 64)
    (hidx : index < 3)
    (hp : s.stackSp.toNat ≤ progId.toNat) (hpw : progId.toNat + 32 ≤ 2 ^ 64)
    (hh : s.stackSp.toNat ≤ hash.toNat) (hhw : hash.toNat + 32 ≤ 2 ^ 64)
    (hs : s.stackSp.toNat ≤ sig.toNat) (hsw : sig.toNat + 666 ≤ 2 ^ 64)
    (hkey : readPubkey s (AccountView.keyPtr verifier) = verifierKey)
    (hlo : s.stackSp.toNat ≤ (AccountView.keyPtr verifier).toNat)
    (hnw : (AccountView.keyPtr verifier).toNat + 32 ≤ 2 ^ 64)
    (hmax : Assumptions.ReturnDataWithinMax s.cpiReturnDataHandler)
    (h : Vote.verifySlot bunker verifier progId index hash sig sv = .ok () sv') :
    VerifierAnsweredOne s sv bunker verifier progId index hash sig := by
  obtain ⟨sm, t, pid, hW, hpre, hv, hdl, hdat, hk, hans, hpid⟩ :=
    verifySlot_ok_only_if_verifier_answered_one bunker verifier progId index hash sig sv sv'
      (by omega) (by omega) hbkw (by omega) hdw hidx (by omega) hpw (by omega) hhw (by omega) hsw
      (by rw [M.readPubkey hlo hnw]; exact hkey) (by omega) hnw (by rw [k.1]; exact hmax) h
  unfold VerifierAnsweredOne
  generalize AccountView.dataPtr bunker = d at hd hdw hW hpre hdat ⊢
  have hi : index.toNat < 3 := by have := UInt8.lt_iff_toNat_lt.mp hidx; simpa using this
  have hmul : (index.toUInt64 * KEY_LEN).toNat = index.toNat * 1024 := by
    rw [UInt64.toNat_mul, UInt8.toNat_toUInt64]
    simp only [KEY_LEN, UInt64.reduceToNat]
    omega
  have e112 : (d + OFF_KEYS).toNat = d.toNat + 112 :=
    toNat_add (by simp only [OFF_KEYS, UInt64.reduceToNat]; omega)
  have hpk : (d + OFF_KEYS + index.toUInt64 * KEY_LEN).toNat =
      d.toNat + 112 + index.toNat * 1024 := by
    rw [toNat_add (by rw [e112, hmul]; omega), e112, hmul]
  have e72 : (d + OFF_NONCE).toNat = d.toNat + 72 :=
    toNat_add (by simp only [OFF_NONCE, UInt64.reduceToNat]; omega)
  have rn : sv.readU64 (d + OFF_NONCE) = s.readU64 (d + OFF_NONCE) :=
    M.readU64 (by rw [e72]; omega) (by rw [e72]; omega)
  have rk : memReadBytes sv.mem (d + OFF_KEYS + index.toUInt64 * KEY_LEN) 1024 =
      memReadBytes s.mem (d + OFF_KEYS + index.toUInt64 * KEY_LEN) 1024 :=
    memReadBytes_of_memAbove M (by rw [hpk]; omega) (by rw [hpk]; omega)
  rw [rn] at hW hdat
  rw [rk, memReadBytes_of_memAbove M hsw hs, memReadBytes_of_memAbove M hpw hp,
    memReadBytes_of_memAbove M hbkw hbk, memReadBytes_of_memAbove M hhw hh] at hdat
  exact ⟨l, u, M, k, sm, t, pid, hW, hpre, hv, hdl, hdat, hk.trans k.1, hans, hpid⟩

end VerifySlot

open VerifierPin VerdictOrigin VerifySlot Frames in
/-- **`approve` succeeds only if the pinned verifier answered `[1]` to the request for the
    stored key in the named slot, the instruction's signature and the approval message over the
    pending hash (all read in the state `approve` starts in).** From any state `s` where the
    bunker account (`bunker`, the first account view, `s.readU64 views`) has its key and its
    3192-byte data at or above the stack pointer without wrap, the verifier account (`verifier`,
    the second view, `s.readU64 (views + 8)`) has its key there too, the 668 instruction-data
    bytes at `ixPtr` and the 32 bytes at `progId` lie there too, the stack has 2136 bytes
    (`checkVoting`'s 120 + `verifySlot`'s 120 + `cpiVerify`'s 1896;
    `Assumptions.stack_has_room`, `Assumptions.accounts_above_stack`), and Agave's return-data
    cap holds (`hmax`): if `Vote.approve` succeeds, then for `sv`, the state `checkVoting`
    leaves when run from `s` (`approve` calls `verifySlot` from it: everything in between is
    pure), `verifySlot` succeeds from `sv` and `VerifierAnsweredOne` holds for `bunker`,
    `verifier`, `progId`, slot index `s.readU8 (ixPtr + 1)` (the byte after the tag), the
    pending hash at `d + OFF_PENDING_HASH` (`d` the bunker's data) and the signature at
    `ixPtr + 2`. Since `checkVoting`, `verifySlot`'s message write and `cpiVerifyPre` are
    deterministic, `sv`, `sm` and `t` are the states of the actual run: the CPI
    went to `VERIFIER_ID` with data `1 ‖ s's key slot ‖ s's 666 signature bytes ‖ the approval
    message over s's program id, bunker key, nonce and pending hash`, and the return-data
    handler answered it with exactly `[1]`. `index < 3` and the verifier key being
    `VERIFIER_ID` are not hypotheses (`checkKeyIndex` and `checkVerifier` check them before the
    call). It says nothing about what code runs at `VERIFIER_ID` or that a `[1]` answer means a
    valid Falcon signature (`Assumptions.verifier_program_is_falcon_verify`). -/
theorem approve_ok_only_if_verifier_answered_one (views n ixPtr ixLen progId : UInt64)
    (s s' : SvmState)
    (hsp : 2136 ≤ s.stackSp.toNat)
    (hbk : s.stackSp.toNat ≤ (AccountView.keyPtr (s.readU64 views)).toNat)
    (hbkw : (AccountView.keyPtr (s.readU64 views)).toNat + 32 ≤ 2 ^ 64)
    (hd : s.stackSp.toNat ≤ (AccountView.dataPtr (s.readU64 views)).toNat)
    (hdw : (AccountView.dataPtr (s.readU64 views)).toNat + 3192 ≤ 2 ^ 64)
    (hvk : s.stackSp.toNat ≤ (AccountView.keyPtr (s.readU64 (views + 8))).toNat)
    (hvkw : (AccountView.keyPtr (s.readU64 (views + 8))).toNat + 32 ≤ 2 ^ 64)
    (hix : s.stackSp.toNat ≤ ixPtr.toNat) (hixw : ixPtr.toNat + 668 ≤ 2 ^ 64)
    (hp : s.stackSp.toNat ≤ progId.toNat) (hpw : progId.toNat + 32 ≤ 2 ^ 64)
    (hmax : Assumptions.ReturnDataWithinMax s.cpiReturnDataHandler)
    (h : Vote.approve views n ixPtr ixLen progId s = .ok () s') :
    ∃ sv : SvmState,
      Vote.checkVoting (s.readU64 views) progId s = .ok () sv ∧
      (∃ sv', Vote.verifySlot (s.readU64 views) (s.readU64 (views + 8)) progId
        (s.readU8 (ixPtr + 1)) (AccountView.dataPtr (s.readU64 views) + OFF_PENDING_HASH)
        (ixPtr + 2) sv = .ok () sv') ∧
      VerifierAnsweredOne s sv (s.readU64 views) (s.readU64 (views + 8)) progId
        (s.readU8 (ixPtr + 1)) (AccountView.dataPtr (s.readU64 views) + OFF_PENDING_HASH)
        (ixPtr + 2) := by
  have hlt := s.stackSp.toNat_lt
  unfold Vote.approve at h
  simp only [bind_ok_iff] at h
  obtain ⟨_, s1, h1, _, s2, h2, bunker, s3, h3, verifier, s4, h4, _, s5, h5, _, s6, h6,
    index, s7, h7, pending, s8, h8, h9⟩ := h
  obtain ⟨hb, hv, hkey, hcv, l6, u6, M6, k6⟩ := vote_prefix (by omega) h1 h2 h3 h4 h5 h6
  subst bunker verifier
  have e1 : (ixPtr + 1).toNat = ixPtr.toNat + 1 :=
    toNat_add (by simp only [UInt64.reduceToNat]; omega)
  have e2 : (ixPtr + 2).toNat = ixPtr.toNat + 2 :=
    toNat_add (by simp only [UInt64.reduceToNat]; omega)
  have e80 : (AccountView.dataPtr (s.readU64 views) + OFF_PENDING_HASH).toNat =
      (AccountView.dataPtr (s.readU64 views)).toNat + 80 :=
    toNat_add (by simp only [OFF_PENDING_HASH, UInt64.reduceToNat]; omega)
  obtain ⟨hi, hs7⟩ := (loadU8_ok_iff _ _ _ _ _).mp h7
  subst s7
  rw [M6.readU8 (by omega)] at hi
  subst index
  obtain ⟨-, hs8⟩ := (loadU8_ok_iff _ _ _ _ _).mp h8
  subst s8
  split at h9
  · simp only [bind_ok_iff] at h9
    obtain ⟨_, s10, h10, appr, s11, h11, h12⟩ := h9
    obtain ⟨hs10, hidx⟩ := checkKeyIndex_ok h10
    subst s10
    obtain ⟨-, hs11⟩ := (loadU8_ok_iff _ _ _ _ _).mp h11
    subst s11
    split at h12
    · exact absurd h12 bfail_bind_ne
    · rw [bind_ok_iff] at h12
      obtain ⟨_, s13, h13, -⟩ := h12
      exact ⟨s6, hcv, ⟨s13, h13⟩, verifySlot_lift hsp l6 u6 M6 k6 hbk hbkw hd hdw
        hidx hp hpw (by omega) (by omega) (by omega) (by omega) hkey hvk hvkw hmax h13⟩
  · exact absurd h9 bfail_bind_ne

open VerifierPin VerdictOrigin VerifySlot Frames in
/-- **`propose` succeeds only if the pinned verifier answered `[1]` to the request for the
    stored key in the named slot, the instruction's signature and the approval message over the
    proposed hash (all read in the state `propose` starts in).** Hypotheses as
    `approve_ok_only_if_verifier_answered_one`, with the 700 instruction-data bytes at `ixPtr`.
    If `Vote.propose` succeeds (it fails `AlreadyApproved` or calls `verifySlot` exactly once),
    then for `sv`, the state `checkVoting` leaves when run from `s` (the `verifySlot` call
    state: everything in between is pure), `verifySlot` succeeds from `sv` and
    `VerifierAnsweredOne` holds for `bunker = s.readU64 views`,
    `verifier = s.readU64 (views + 8)`, `progId`, slot index `s.readU8 (ixPtr + 33)`, the
    action hash at `ixPtr + 1` and the signature at `ixPtr + 34` (`sv`, `sm`, `t` are the
    states of the actual run, as for `approve`): the CPI went to `VERIFIER_ID` with data
    `1 ‖ s's key slot ‖ s's 666 signature bytes ‖ the approval message over s's program id,
    bunker key, nonce and the 32 hash bytes at ixPtr + 1`, and the return-data handler answered
    it with exactly `[1]`. `index < 3` and the verifier key being `VERIFIER_ID` are not
    hypotheses (`checkKeyIndex`, `checkVerifier`).
    Nothing about what code runs at `VERIFIER_ID` or Falcon soundness
    (`Assumptions.verifier_program_is_falcon_verify`). -/
theorem propose_ok_only_if_verifier_answered_one (views n ixPtr ixLen progId : UInt64)
    (s s' : SvmState)
    (hsp : 2136 ≤ s.stackSp.toNat)
    (hbk : s.stackSp.toNat ≤ (AccountView.keyPtr (s.readU64 views)).toNat)
    (hbkw : (AccountView.keyPtr (s.readU64 views)).toNat + 32 ≤ 2 ^ 64)
    (hd : s.stackSp.toNat ≤ (AccountView.dataPtr (s.readU64 views)).toNat)
    (hdw : (AccountView.dataPtr (s.readU64 views)).toNat + 3192 ≤ 2 ^ 64)
    (hvk : s.stackSp.toNat ≤ (AccountView.keyPtr (s.readU64 (views + 8))).toNat)
    (hvkw : (AccountView.keyPtr (s.readU64 (views + 8))).toNat + 32 ≤ 2 ^ 64)
    (hix : s.stackSp.toNat ≤ ixPtr.toNat) (hixw : ixPtr.toNat + 700 ≤ 2 ^ 64)
    (hp : s.stackSp.toNat ≤ progId.toNat) (hpw : progId.toNat + 32 ≤ 2 ^ 64)
    (hmax : Assumptions.ReturnDataWithinMax s.cpiReturnDataHandler)
    (h : Vote.propose views n ixPtr ixLen progId s = .ok () s') :
    ∃ sv : SvmState,
      Vote.checkVoting (s.readU64 views) progId s = .ok () sv ∧
      (∃ sv', Vote.verifySlot (s.readU64 views) (s.readU64 (views + 8)) progId
        (s.readU8 (ixPtr + 33)) (ixPtr + 1) (ixPtr + 34) sv = .ok () sv') ∧
      VerifierAnsweredOne s sv (s.readU64 views) (s.readU64 (views + 8)) progId
        (s.readU8 (ixPtr + 33)) (ixPtr + 1) (ixPtr + 34) := by
  have hlt := s.stackSp.toNat_lt
  unfold Vote.propose at h
  simp only [bind_ok_iff] at h
  obtain ⟨_, s1, h1, _, s2, h2, bunker, s3, h3, verifier, s4, h4, _, s5, h5, _, s6, h6,
    index, s7, h7, _, s8, h8, pending, s9, h9, same, s10, h10, appr, s11, h11, h12⟩ := h
  obtain ⟨hb, hv, hkey, hcv, l6, u6, M6, k6⟩ := vote_prefix (by omega) h1 h2 h3 h4 h5 h6
  subst bunker verifier
  have e1 : (ixPtr + 1).toNat = ixPtr.toNat + 1 :=
    toNat_add (by simp only [UInt64.reduceToNat]; omega)
  have e33 : (ixPtr + 33).toNat = ixPtr.toNat + 33 :=
    toNat_add (by simp only [UInt64.reduceToNat]; omega)
  have e34 : (ixPtr + 34).toNat = ixPtr.toNat + 34 :=
    toNat_add (by simp only [UInt64.reduceToNat]; omega)
  obtain ⟨hi, hs7⟩ := (loadU8_ok_iff _ _ _ _ _).mp h7
  subst s7
  rw [M6.readU8 (by omega)] at hi
  subst index
  obtain ⟨hs8, hidx⟩ := checkKeyIndex_ok h8
  subst s8
  obtain ⟨-, hs9⟩ := (loadU8_ok_iff _ _ _ _ _).mp h9
  subst s9
  obtain ⟨-, hs10⟩ := (pubkeyEq_ok_iff _ _ _ _ _).mp h10
  subst s10
  obtain ⟨-, hs11⟩ := (loadU8_ok_iff _ _ _ _ _).mp h11
  subst s11
  split at h12
  · exact absurd h12 bfail_bind_ne
  · rw [bind_ok_iff] at h12
    obtain ⟨_, s13, h13, -⟩ := h12
    exact ⟨s6, hcv, ⟨s13, h13⟩, verifySlot_lift hsp l6 u6 M6 k6 hbk hbkw hd hdw
      hidx hp hpw (by omega) (by omega) (by omega) (by omega) hkey hvk hvkw hmax h13⟩

end LeanBunker.Proofs
