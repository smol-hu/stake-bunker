/-
  LeanBunker.Proofs.VerifySlot — what `Vote.verifySlot` (the one place every Falcon-512
  signature check goes through: `propose`, `approve`, `executeWithSigs`) asks the verifier, and
  what a success means.

  * `approvalMessageBytes`: the 119-byte approval message of SPEC §4 as a byte list, checked by
    kernel evaluation against a vector printed by the Rust `core::approval_message`
    (`approvalMessageBytes_witness`).
  * `writeApprovalMessage_ok`: `Message.writeApprovalMessage` writes exactly those bytes, of the
    32-byte inputs it reads, and changes nothing else.
  * `verifySlot_ok_only_if_verifier_answered_one`: under layout hypotheses (accounts and
    instruction data above the stack pointer, no wrap, stack room), Agave's return-data cap
    (`hmax`) and `hkey` (the `verifier` account's key is `VERIFIER_ID`, what `checkVerifier_ok`
    gives where the handlers run `checkVerifier`), if `verifySlot` succeeds then its CPI went
    to `VERIFIER_ID` with data exactly `1 ‖ key slot ‖ sig ‖ approval message`, and the
    return-data handler answered it with `[1]`.
    It composes `writeApprovalMessage_ok` with `cpiVerify_true_only_if_verifier_answered_one`,
    discharging that theorem's `VerifyInputsAbove` premise.
  Nothing here says what code runs at `VERIFIER_ID` or that Falcon is sound
  (`Assumptions.verifier_program_is_falcon_verify`).
-/
import LeanBunker.Proofs.VerdictOrigin
import LeanBunker.Handlers.Vote

open LeanSVM LeanSVM.Verify

namespace LeanBunker.Proofs

open Lib

/-- The domain prefix `b"stake-bunker v1"` of the approval message (SPEC §4): its 15 ASCII
    bytes (`approvalDomain_ascii`). -/
def approvalDomain : List UInt8 :=
  [0x73, 0x74, 0x61, 0x6b, 0x65, 0x2d, 0x62, 0x75, 0x6e, 0x6b, 0x65, 0x72, 0x20, 0x76, 0x31]

/-- The approval message (SPEC §4, `core/src/message.rs`) as bytes:
    `b"stake-bunker v1" ‖ progId ‖ bunker ‖ nonce (8 bytes, little-endian) ‖ hash`.
    For 32-byte `progId`, `bunker` and `hash` it is 119 bytes. -/
def approvalMessageBytes (progId bunker : List UInt8) (nonce : UInt64) (hash : List UInt8) :
    List UInt8 :=
  approvalDomain ++ progId ++ bunker ++ u64ToLeBytes nonce ++ hash

namespace VerifySlot

/-- `approvalDomain` is the ASCII (UTF-8) encoding of `"stake-bunker v1"`. -/
theorem approvalDomain_ascii : approvalDomain = "stake-bunker v1".toUTF8.toList := by
  decide +kernel

/-- Witness against the Rust spec: the vector is what `stake_bunker_core::approval_message`
    returns for program id `[0, 1, …, 31]`, bunker `[0x40, …, 0x5f]`, nonce
    `0x1122_3344_5566_7788` and action hash `[0xa0, …, 0xbf]`; the Rust test
    `message_witness_vector` (`core/tests/core.rs`) asserts the same 119 bytes. -/
theorem approvalMessageBytes_witness :
    approvalMessageBytes ((List.range 32).map Nat.toUInt8)
        ((List.range 32).map fun i => (0x40 + i).toUInt8) 0x1122334455667788
        ((List.range 32).map fun i => (0xa0 + i).toUInt8) =
      [0x73, 0x74, 0x61, 0x6b, 0x65, 0x2d, 0x62, 0x75, 0x6e, 0x6b, 0x65, 0x72, 0x20, 0x76, 0x31,
       0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e,
       0x0f, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d,
       0x1e, 0x1f, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a, 0x4b, 0x4c,
       0x4d, 0x4e, 0x4f, 0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59, 0x5a, 0x5b,
       0x5c, 0x5d, 0x5e, 0x5f, 0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11, 0xa0, 0xa1, 0xa2,
       0xa3, 0xa4, 0xa5, 0xa6, 0xa7, 0xa8, 0xa9, 0xaa, 0xab, 0xac, 0xad, 0xae, 0xaf, 0xb0, 0xb1,
       0xb2, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7, 0xb8, 0xb9, 0xba, 0xbb, 0xbc, 0xbd, 0xbe, 0xbf] := by
  decide

open VerifierPin VerdictOrigin

/-! #### Byte ranges -/

theorem memReadBytes_length (m : UInt64 → UInt8) :
    ∀ (a : UInt64) (n : Nat), (memReadBytes m a n).length = n
  | _, 0 => rfl
  | a, n + 1 => by simp [memReadBytes, memReadBytes_length m (a + 1) n]

theorem pubkeyToBytes_length (k : Pubkey) : (pubkeyToBytes k).length = 32 := rfl

/-- Bytes outside the range a `MemOutside` run may change read the same. -/
theorem memReadBytes_of_memOutside {lo hi : Nat} {s s' : SvmState} (h : MemOutside lo hi s s')
    {p : UInt64} {n : Nat} (hw : p.toNat + n ≤ 2 ^ 64) (hd : p.toNat + n ≤ lo ∨ hi ≤ p.toNat) :
    memReadBytes s'.mem p n = memReadBytes s.mem p n :=
  memReadBytes_congr _ _ n p p fun i hi' => h _ (by rw [addN_toNat _ _ (by omega)]; omega)

/-- Bytes at or above `lo` read the same across a `MemAbove lo` run. -/
theorem memReadBytes_of_memAbove {lo : Nat} {s s' : SvmState} (h : MemAbove lo s s')
    {p : UInt64} {n : Nat} (hw : p.toNat + n ≤ 2 ^ 64) (hp : lo ≤ p.toNat) :
    memReadBytes s'.mem p n = memReadBytes s.mem p n :=
  memReadBytes_congr _ _ n p p fun i hi' => h _ (by rw [addN_toNat _ _ (by omega)]; omega)

theorem MemOutside.mono {lo hi hi' : Nat} {s s' : SvmState} (h : MemOutside lo hi s s')
    (hh : hi ≤ hi') : MemOutside lo hi' s s' := fun x hx => h x (by omega)

/-! #### `Wrote a bs s s'`: the run wrote `bs` at `a` and nothing else -/

/-- From `s` to `s'`: the `bs.length` bytes at `a` are `bs`, no byte outside
    `[a, a + bs.length)` changed, and the CPI-decode fields (`Keeps`) and the stack pointer are
    those of `s`. -/
def Wrote (a : UInt64) (bs : List UInt8) (s s' : SvmState) : Prop :=
  memReadBytes s'.mem a bs.length = bs ∧ MemOutside a.toNat (a.toNat + bs.length) s s' ∧
    Keeps s s' ∧ s'.stackSp = s.stackSp

/-- Two adjacent writes are one. -/
theorem Wrote.append {a b : UInt64} {bs cs : List UInt8} {s1 s2 s3 : SvmState}
    (hw : a.toNat + bs.length + cs.length < 2 ^ 64) (hb : b.toNat = a.toNat + bs.length)
    (h1 : Wrote a bs s1 s2) (h2 : Wrote b cs s2 s3) : Wrote a (bs ++ cs) s1 s3 := by
  obtain ⟨r1, o1, k1, p1⟩ := h1
  obtain ⟨r2, o2, k2, p2⟩ := h2
  have eb : b = a + UInt64.ofNat bs.length :=
    UInt64.toNat_inj.mp (by rw [hb, addN_toNat _ _ (by omega)])
  refine ⟨?_, fun x hx => ?_, k1.trans k2, p2.trans p1⟩
  · rw [List.length_append, memReadBytes_add, ← eb, r2,
      memReadBytes_of_memOutside o2 (by omega) (Or.inl (by omega)), r1]
  · rw [List.length_append] at hx
    rw [o2 x (by omega), o1 x (by omega)]

theorem Wrote.writeU8 (s : SvmState) (a : UInt64) (v : UInt8) :
    Wrote a [v] s (s.writeU8 a v) := by
  refine ⟨?_, fun x hx => mem_writeU8_ne _ _ _ _ (fun e => by
    subst e; simp only [List.length_singleton] at hx; omega), ⟨rfl, rfl, rfl⟩, rfl⟩
  show [(s.writeU8 a v).mem a] = [v]
  rw [mem_writeU8_same]

theorem Wrote.writeU16 (s : SvmState) (a : UInt64) (v : UInt16) (ha : a.toNat + 2 < 2 ^ 64) :
    Wrote a ([v.toUInt8] ++ [(v >>> 8).toUInt8]) s (s.writeU16 a v) :=
  (Wrote.writeU8 s a v.toUInt8).append (by simp only [List.length_singleton]; omega)
    (toNat_add (by simp only [UInt64.reduceToNat]; omega)) (Wrote.writeU8 _ (a + 1) _)

theorem Wrote.writeU32 (s : SvmState) (a : UInt64) (v : UInt32) (ha : a.toNat + 4 < 2 ^ 64) :
    Wrote a (([v.toUInt16.toUInt8] ++ [(v.toUInt16 >>> 8).toUInt8]) ++
      ([(v >>> 16).toUInt16.toUInt8] ++ [((v >>> 16).toUInt16 >>> 8).toUInt8]))
      s (s.writeU32 a v) := by
  have e2 : (a + 2).toNat = a.toNat + 2 := toNat_add (by simp only [UInt64.reduceToNat]; omega)
  exact (Wrote.writeU16 s a v.toUInt16 (by omega)).append
    (by simp only [List.length_append, List.length_singleton]; omega)
    (by simp only [List.length_append, List.length_singleton]; exact e2)
    (Wrote.writeU16 _ (a + 2) _ (by rw [e2]; omega))

theorem Wrote.writeU64 (s : SvmState) (a v : UInt64) (ha : a.toNat + 8 ≤ 2 ^ 64) :
    Wrote a (u64ToLeBytes v) s (s.writeU64 a v) := by
  refine ⟨?_, fun x hx => mem_writeU64_outside_span _ _ _ _ ha (fun hs => by
    unfold inSpan at hs; simp only [u64ToLeBytes, List.length_cons, List.length_nil] at hx
    simp only [UInt64.reduceToNat] at hs; omega), ⟨rfl, rfl, rfl⟩, rfl⟩
  show memReadBytes _ a 8 = _
  rw [memReadBytes_8_eq_u64ToLeBytes, memReadU64_eq_readU64, readU64_writeU64_same']

theorem Wrote.writePubkey (s : SvmState) (a : UInt64) (k : Pubkey) (ha : a.toNat + 32 ≤ 2 ^ 64) :
    Wrote a (pubkeyToBytes k) s (writePubkey s a k) := by
  refine ⟨?_, fun x hx => mem_writePubkey_outside_span _ _ _ _ ha (fun hs => by
    unfold inSpan at hs; rw [pubkeyToBytes_length] at hx
    simp only [UInt64.reduceToNat] at hs; omega), ⟨rfl, rfl, rfl⟩, rfl⟩
  rw [pubkeyToBytes_length, memReadBytes_32_eq_pubkeyToBytes, readPubkey_writePubkey_same _ _ _ ha]

/-- `pubkeyCopy` from a source apart from the destination writes the source's 32 bytes. -/
theorem Wrote.pubkeyCopy {dst src : UInt64} {s s' : SvmState} (hd : dst.toNat + 32 ≤ 2 ^ 64)
    (hs : src.toNat + 32 ≤ 2 ^ 64) (hdj : src.toNat + 32 ≤ dst.toNat ∨ dst.toNat + 32 ≤ src.toNat)
    (h : LeanSVM.pubkeyCopy dst src s = .ok () s') :
    Wrote dst (memReadBytes s.mem src 32) s s' := by
  rw [pubkeyCopy_ok_iff _ _ _ _ (by unfold spansDisjoint; simp only [UInt64.reduceToNat]; omega)
    hd hs] at h
  subst h
  rw [memReadBytes_32_eq_pubkeyToBytes]
  exact Wrote.writePubkey _ _ _ hd

/-- The 32 bytes at `p` do not wrap and lie outside the message `[out, out + 119)`. -/
def ClearOfMsg (out p : UInt64) : Prop :=
  p.toNat + 32 ≤ 2 ^ 64 ∧ (p.toNat + 32 ≤ out.toNat ∨ out.toNat + 119 ≤ p.toNat)

/-- Lengths of the byte lists `writeApprovalMessage_ok` builds. -/
local macro "msg_lens" : tactic =>
  `(tactic| ((try simp only [List.length_append, List.length_cons, List.length_nil, u64ToLeBytes,
    pubkeyToBytes_length, memReadBytes_length, Nat.reduceAdd, UInt64.reduceToNat]) <;> omega))

/-- **What `Message.writeApprovalMessage` writes.** If it succeeds from `s` to `s'`, and the
    32-byte inputs `progId`, `bunkerKey`, `hash` lie apart from `[out, out + 119)` and nothing
    wraps, then the 119 bytes at `out` in `s'` are `approvalMessageBytes` of the 32 bytes at
    `progId`, `bunkerKey` and `hash` in `s` and of `nonce`; no byte outside `[out, out + 119)`
    changed; and the return-data handler, caller program id, transaction allocation (`Keeps`)
    and stack pointer are `s`'s. The inputs may overlap each other (`approve` passes a `hash`
    inside the bunker's data). -/
theorem writeApprovalMessage_ok {out progId bunkerKey nonce hash : UInt64} {s s' : SvmState}
    (hout : out.toNat + 119 < 2 ^ 64) (hp : ClearOfMsg out progId)
    (hk : ClearOfMsg out bunkerKey) (hh : ClearOfMsg out hash)
    (h : Message.writeApprovalMessage out progId bunkerKey nonce hash s = .ok () s') :
    memReadBytes s'.mem out 119 =
        approvalMessageBytes (memReadBytes s.mem progId 32) (memReadBytes s.mem bunkerKey 32)
          nonce (memReadBytes s.mem hash 32) ∧
      MemOutside out.toNat (out.toNat + 119) s s' ∧ Keeps s s' ∧ s'.stackSp = s.stackSp := by
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hk1, hk2⟩ := hk
  obtain ⟨hh1, hh2⟩ := hh
  unfold Message.writeApprovalMessage at h
  simp only [bind_ok_iff, Message.MSG_OFF_PROGRAM_ID, Message.MSG_OFF_BUNKER,
    Message.MSG_OFF_NONCE, Message.MSG_OFF_HASH] at h
  obtain ⟨_, s1, h1, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, h5, _, s6, h6, _, s7, h7, h8⟩ := h
  rw [storeU64_ok_iff] at h1 h7
  rw [storeU32_ok_iff] at h2
  rw [storeU16_ok_iff] at h3
  rw [storeU8_ok_iff] at h4
  have e : ∀ k : UInt64, k.toNat ≤ 119 → (out + k).toNat = out.toNat + k.toNat :=
    fun k hk => toNat_add (by omega)
  have w1 := Wrote.writeU64 s out 0x75622d656b617473 (by omega)
  rw [u64_add_0] at h1
  rw [← h1] at w1
  have w2 := Wrote.writeU32 s1 (out + 8) 0x72656b6e (by rw [e 8 (by decide)]; simp; omega)
  rw [← h2] at w2
  have w3 := Wrote.writeU16 s2 (out + 12) 0x7620 (by rw [e 12 (by decide)]; simp; omega)
  rw [← h3] at w3
  have w4 := Wrote.writeU8 s3 (out + 14) 0x31
  rw [← h4] at w4
  have w14 := ((w1.append (by msg_lens) (by rw [e 8 (by decide)]; msg_lens) w2).append (by msg_lens)
    (by rw [e 12 (by decide)]; msg_lens) w3).append (by msg_lens)
    (by rw [e 14 (by decide)]; msg_lens) w4
  have o4 := MemOutside.mono w14.2.1 (hi' := out.toNat + 119) (by msg_lens)
  have w5 := Wrote.pubkeyCopy (by rw [e 15 (by decide)]; simp; omega) hp1
    (by rw [e 15 (by decide)]; simp; omega) h5
  rw [memReadBytes_of_memOutside o4 hp1 hp2] at w5
  have w15 := w14.append (by msg_lens) (by rw [e 15 (by decide)]; msg_lens) w5
  have o5 := MemOutside.mono w15.2.1 (hi' := out.toNat + 119) (by msg_lens)
  have w6 := Wrote.pubkeyCopy (by rw [e 47 (by decide)]; simp; omega) hk1
    (by rw [e 47 (by decide)]; simp; omega) h6
  rw [memReadBytes_of_memOutside o5 hk1 hk2] at w6
  have w16 := w15.append (by msg_lens) (by rw [e 47 (by decide)]; msg_lens) w6
  have w7 := Wrote.writeU64 s6 (out + 79) nonce (by rw [e 79 (by decide)]; simp; omega)
  rw [← h7] at w7
  have w17 := w16.append (by msg_lens) (by rw [e 79 (by decide)]; msg_lens) w7
  have o7 := MemOutside.mono w17.2.1 (hi' := out.toNat + 119) (by msg_lens)
  have w8 := Wrote.pubkeyCopy (by rw [e 87 (by decide)]; simp; omega) hh1
    (by rw [e 87 (by decide)]; simp; omega) h8
  rw [memReadBytes_of_memOutside o7 hh1 hh2] at w8
  have w18 := w17.append (by msg_lens) (by rw [e 87 (by decide)]; msg_lens) w8
  obtain ⟨r, o, k, p⟩ := w18
  have hdom : u64ToLeBytes 0x75622d656b617473 ++
      (([(0x72656b6e : UInt32).toUInt16.toUInt8] ++
          [((0x72656b6e : UInt32).toUInt16 >>> 8).toUInt8]) ++
        ([((0x72656b6e : UInt32) >>> 16).toUInt16.toUInt8] ++
          [(((0x72656b6e : UInt32) >>> 16).toUInt16 >>> 8).toUInt8])) ++
      ([(0x7620 : UInt16).toUInt8] ++ [((0x7620 : UInt16) >>> 8).toUInt8]) ++ [0x31] =
      approvalDomain := by decide
  rw [hdom] at r o
  have hl : (approvalDomain ++ memReadBytes s.mem progId 32 ++ memReadBytes s.mem bunkerKey 32 ++
      u64ToLeBytes nonce ++ memReadBytes s.mem hash 32).length = 119 := by
    simp [memReadBytes_length, approvalDomain, u64ToLeBytes]
  rw [hl] at r o
  exact ⟨r, o, k, p⟩

end VerifySlot

open VerifierPin VerdictOrigin VerifySlot in
/-- **`verifySlot` succeeds only if the pinned verifier answered `[1]` to the request for the
    stored key, the given signature and the approval message (no `VerifyInputsAbove` premise).**
    From any state `s` where
    * the bunker account's key (32 bytes) and data (the 3192-byte account layout) lie at or above
      the stack pointer and do not wrap, and `index < 3`;
    * `progId`, `hash` (32 bytes each) and `sig` (666 bytes) lie at or above the stack pointer
      and do not wrap (`hash` may lie inside the bunker's data, as `approve` passes it);
    * the `verifier` account's key is `VERIFIER_ID`, at or above the stack pointer;
    * the stack has room for `verifySlot`'s 120-byte message buffer and `cpiVerify`'s 1896-byte
      buffer (`Assumptions.stack_has_room`); the layout hypotheses are
      `Assumptions.accounts_above_stack`;
    * `hmax`: Agave's 1024-byte return-data cap (`Assumptions.ReturnDataWithinMax`);
    if `Vote.verifySlot bunker verifier progId index hash sig` succeeds, then with `sm` the state
    after the approval message is written (at `s.stackSp - 120`), `t` the state `cpiVerify`'s
    CPI is made from (`cpiVerifyPre`'s, `cpiVerify_factors_at_cpi`; both prefixes are
    deterministic) and `inv` the invocation that CPI decodes from `t`:
    * `inv` is `ToVerifier`, with data length `1691 + 119`;
    * its data bytes are exactly the Verify tag 1, the 1024 bytes of key slot `index`
      (`d + OFF_KEYS + index * KEY_LEN`, `d` the bunker's data), the 666 bytes at `sig`, and
      `approvalMessageBytes` of the 32 bytes at `progId`, the bunker's 32 key bytes, the bunker's
      nonce (the u64 at `d + OFF_NONCE`) and the 32 bytes at `hash`, all read in `s`;
    * the return-data handler (`s`'s) answered `inv` with exactly `some (pid, [1])`, `pad32 pid`
      being `VERIFIER_ID`'s 32 bytes.
    In lean-svm the callee's answer is an arbitrary function of (memory, invocation); this says
    which answer `verifySlot` accepts and to which request, not what code runs at
    `VERIFIER_ID` (`Assumptions.verifier_program_is_falcon_verify`) nor that a `[1]` answer means
    a valid Falcon signature.
    Non-vacuity: `verifySlot_ok_witness` (a concrete state meeting every hypothesis, from which
    `verifySlot` succeeds). -/
theorem verifySlot_ok_only_if_verifier_answered_one (bunker verifier : AccountView) (progId : Ptr)
    (index : UInt8) (hash sig : Ptr) (s s' : SvmState)
    (hsp : 2016 ≤ s.stackSp.toNat)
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
    (h : Vote.verifySlot bunker verifier progId index hash sig s = .ok () s') :
    ∃ (sm t : SvmState) (pid : List UInt8),
      Message.writeApprovalMessage (s.stackSp - 120) progId (AccountView.keyPtr bunker)
          (s.readU64 (AccountView.dataPtr bunker + OFF_NONCE)) hash
          { s with stackSp := s.stackSp - 120 } = .ok () sm ∧
      cpiVerifyPre verifier (AccountView.dataPtr bunker + OFF_KEYS + index.toUInt64 * KEY_LEN)
          sig (s.stackSp - 120) Message.APPROVAL_MSG_LEN sm = .ok (s.stackSp - 120 - 1896) t ∧
      let inv := decodeCpiInvocation t.mem (s.stackSp - 120 - 1896) 0 0 0 0 t.callerProgramId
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
      pad32 pid = pubkeyToBytes verifierKey := by
  unfold Vote.verifySlot at h
  simp only [bind_ok_iff] at h
  obtain ⟨msg, s1, h1, nonce, s2, h2, _, s3, h3, ok, s4, h4, h5⟩ := h
  obtain ⟨hmsg, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp h1
  rw [show ((120 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 120 by decide] at hmsg
  subst hmsg
  obtain ⟨rfl, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp h2
  -- `unless ok do fail .badSignature` succeeded
  have hok : ok = true := by
    cases ok
    · simp [LeanBunker.fail, SolanaM.fail] at h5
    · rfl
  subst hok
  generalize hD : AccountView.dataPtr bunker = d at hd hdw h3 h4 ⊢
  have hlt := s.stackSp.toNat_lt
  have hm : (s.stackSp - 120).toNat = s.stackSp.toNat - 120 := by
    rw [UInt64.toNat_sub_of_le _ _
      (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))]
    simp only [UInt64.reduceToNat]
  -- the message
  obtain ⟨hmsgB, hout3, hk3, hsp3⟩ := writeApprovalMessage_ok (by omega)
    ⟨hpw, Or.inr (by omega)⟩ ⟨hbkw, Or.inr (by omega)⟩ ⟨hhw, Or.inr (by omega)⟩ h3
  have hsp3' : s3.stackSp = s.stackSp - 120 := hsp3
  have M3 : MemAbove s.stackSp.toNat s s3 := fun x hx => hout3 x (Or.inr (by omega))
  -- the key slot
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
  -- the CPI
  obtain ⟨t, pid, hpre, hv, hdl, hdat, hk, hans, hpid⟩ :=
    cpiVerify_true_only_if_verifier_answered_one verifier _ sig _ _ s3 s4
      (by rw [M3.readPubkey hlo hnw]; exact hkey) (by rw [hsp3', hm]; omega) hnw
      (by rw [hsp3', hm]; omega) (by rw [hk3.1]; exact hmax) h4
  rw [hsp3'] at hpre hv hdl hdat hans
  have hdat' := hdat ⟨by rw [hsp3', hm, hpk]; omega, by rw [hpk]; omega,
    by rw [hsp3', hm]; omega, hsw, Nat.le_of_eq (congrArg UInt64.toNat hsp3'),
    by rw [hm, show (Message.APPROVAL_MSG_LEN).toNat = 119 from rfl]; omega⟩
  rw [memReadBytes_of_memAbove (p := d + OFF_KEYS + index.toUInt64 * KEY_LEN) (n := 1024) M3
      (by rw [hpk]; omega) (by rw [hpk]; omega),
    memReadBytes_of_memAbove M3 hsw hs,
    show (Message.APPROVAL_MSG_LEN).toNat = 119 from rfl, hmsgB] at hdat'
  exact ⟨s3, t, pid, h3, hpre, hv, hdl, hdat', hk.trans hk3.1, hans, hpid⟩

end LeanBunker.Proofs
