/-
  LeanBunker.Model.State — the pure state-machine model of the bunker's approval rules
  (layer ① of `notes/2026-12-07-lean-bunker-design.md` §6): its types, state, instructions and
  oracles. `Model.Step` gives the transition function, `Model.Theorems` / `Model.Trace` the
  SPEC §10 invariants, `Model.Witness` concrete runs.

  What is abstract, and why:
  * Every value the program only moves around or compares (prepared Falcon keys, action hashes,
    signatures, action bytes, initializer addresses) is an abstract type with decidable equality
    (`Sorts`). Theorems hold for every choice of them.
  * Every computation the program delegates (Falcon verification over the 119-byte message,
    key decoding/preparation, sha256, strict action decoding and the action's account counts,
    the stake-program CPI) is an `Oracle` field. The verifier CPIs and the action tail return
    `Except Err _`, so their failure paths (a failing CPI, malformed return data) are in the
    model as the oracle's errors. Theorems quantify over every oracle and assume nothing about
    it, except where a statement is explicitly about signatures it accepts.
  * Not modelled:
    - the checks that depend only on the transaction and not on the bunker state, all of which
      run before the first state-dependent check of their handler: verifier program id
      (`IncorrectProgramId`), writable (`InvalidArgument`), owner (`IllegalOwner`), 3192-byte
      layout and discriminator (`InvalidAccountData`), PDA address (`AccountMismatch`),
      account count of the instruction (`NotEnoughAccountKeys`), instruction data length
      (`InvalidInstructionData`; for ExecuteWithSigs `count · 667` bytes). A model state stands
      for a well-formed bunker at its own address, a model instruction for one that passed them;
    - InitBunker's account checks and CPIs (`init` keeps only `BadThreshold`);
    - the `sol_sha256` syscall's error branch (`InvalidArgument`; unreachable for one in-bounds
      slice) and `cpiVerify`'s `msgLen ≤ 119` check (`InvalidArgument`; the message is always
      119 bytes);
    - runtime faults outside the program's control (compute budget, memory access).
    Within the model, `step` makes every other check in the real handlers' order.
  * Bitmaps and flags are abstracted: `present` / `approvals` are `Slot → Bool` (bits 0..2 of a
    byte) and `finalized` / `pending` are `Bool` (a 0/1 byte). Bits 3..7 of the bitmap bytes and
    flag bytes other than 0 and 1 are not represented. Any refinement relation from the real
    3192-byte account to `State` must require bits 3..7 of both bitmaps to be clear and each
    flag byte to be 0 or 1 (the program only ever writes such values, from a zeroed account);
    nothing is claimed about accounts violating that.
-/
import LeanBunker.Errors

namespace LeanBunker.Model

open LeanBunker

deriving instance DecidableEq, Repr for LeanBunker.BunkerError

/-- The non-custom `ProgramError`s the handlers return after the (unmodelled) account checks,
    plus `other` for any error the stake-program CPI reports. -/
inductive Builtin where
  | invalidInstructionData
  | notEnoughAccountKeys
  | invalidAccountData
  | invalidArgument
  | incorrectAuthority
  | incorrectProgramId
  | missingRequiredSignature
  | arithmeticOverflow
  | other (code : Nat)
  deriving DecidableEq, Repr

/-- An instruction error: a SPEC §8 bunker error (the real `BunkerError`) or a built-in one. -/
inductive Err where
  | bunker (e : BunkerError)
  | builtin (b : Builtin)
  deriving DecidableEq, Repr

/-- The abstract value types of the model. `Key` is a prepared (stored) Falcon key, `Raw` a raw
    key as submitted to AddKey/ReplaceKey, `Hash` an action hash, `Sig` a signature, `Bytes` the
    encoded action bytes of Execute/ExecuteWithSigs, `Ctx` everything else the transaction
    brings (the accounts after `bunker, verifier`, and the chain state the stake CPI sees), `Addr`
    an Ed25519 address (the initializer). -/
structure Sorts where
  Key : Type
  Raw : Type
  Hash : Type
  Sig : Type
  Bytes : Type
  Ctx : Type
  Addr : Type
  [decKey : DecidableEq Key]
  [decHash : DecidableEq Hash]
  [decAddr : DecidableEq Addr]

instance (T : Sorts) : DecidableEq T.Key := T.decKey
instance (T : Sorts) : DecidableEq T.Hash := T.decHash
instance (T : Sorts) : DecidableEq T.Addr := T.decAddr

/-- A key slot (`MAX_KEYS = 3`). The byte bitmaps `key_present` / `approvals` become
    `Slot → Bool`: only bits 0..2 can ever be set (every write is at an index below
    `key_count ≤ 3`), and Execute masks the rest away. -/
abbrev Slot := Fin 3

/-- All slots, in order. -/
def allSlots : List Slot := [0, 1, 2]

/-- `u64::MAX`: a nonce that cannot be consumed (`ArithmeticOverflow`). -/
def NONCE_MAX : Nat := 2 ^ 64 - 1

/-- The bunker account's fields (SPEC §3) that the approval rules read or write. `bump` and
    `bunker_id` are not modelled (they only feed the PDA address checks). `nonce` and
    `proposalNonce` are `Nat`; the model fails with `ArithmeticOverflow` exactly where the u64
    code does, so from a 0 nonce they never exceed `NONCE_MAX`. -/
structure State (T : Sorts) where
  initializer : T.Addr
  threshold : Nat
  keyCount : Nat
  present : Slot → Bool
  finalized : Bool
  pending : Bool
  approvals : Slot → Bool
  pendingHash : T.Hash
  nonce : Nat
  proposalNonce : Nat
  keys : Slot → T.Key

/-- A decoded action (SPEC §7). The three stake actions are one opaque case: their accounts and
    CPI are the oracle's (`Oracle.cpi`); the model's job is the approval and nonce rules. -/
inductive Act (Raw : Type) where
  | replaceKey (index : Nat) (raw : Raw)
  | setThreshold (t : Nat)
  | stake

/-- The instructions after InitBunker (SPEC §6), with their decoded data. `caller`/`signs` are
    AddKey's and Finalize's initializer account and whether it signed. A Falcon `sig` is
    checked against the key of slot `index`. `entries` are ExecuteWithSigs' `[key_index, sig]`
    pairs in order (their count is the `count` byte). InitBunker is `init`. -/
inductive Instr (T : Sorts) where
  | addKey (caller : T.Addr) (signs : Bool) (index : Nat) (raw : T.Raw)
  | finalize (caller : T.Addr) (signs : Bool)
  | propose (hash : T.Hash) (index : Nat) (sig : T.Sig)
  | approve (index : Nat) (sig : T.Sig)
  | execute (action : T.Bytes) (ctx : T.Ctx)
  | executeWithSigs (entries : List (Nat × T.Sig)) (action : T.Bytes) (ctx : T.Ctx)

/-- Execute or ExecuteWithSigs: the only instructions that run an action. -/
def Instr.isExecution {T : Sorts} : Instr T → Bool
  | .execute .. => true
  | .executeWithSigs .. => true
  | _ => false

/-- What the program delegates. The two verifier CPIs return `Except Err _`: `.error e` is the
    CPI itself failing (Verifier.lean: the verifier's nonzero return code passed through, or
    `InvalidAccountData` for return data of the wrong length, from another program, or a verdict
    byte other than 0/1), which fails the instruction with `e`; `.ok _` is a well-formed verdict.
    * `valid k n h σ`: `cpiVerify` of `σ` by prepared key `k` over `msg(program_id, bunker, n, h)`
      (SPEC §4; program id and bunker address are fixed for one bunker); `.ok true` = valid,
      `.ok false` = invalid (`BadSignature`). Only ever called with the bunker's current nonce `n`.
      (`cpiVerify`'s `msgLen ≤ 119` check cannot fail: the message is always 119 bytes.)
    * `prepare r`: the `0x09` header check and `cpiPrepare` of raw key `r`; `.ok none` = header
      wrong or not decodable (`BadPubkey`), `.ok (some k)` = prepared key `k`.
    * `sha b`: `sha256(b)` (the `sol_sha256` syscall; its error branch is unreachable for one
      in-bounds slice).
    * `parse b c`: the state-independent part of running action bytes `b` with the rest of the
      transaction `c`, in `runAction` order: known tag, exact account count, strict decoding
      (`InvalidInstructionData`, `NotEnoughAccountKeys`, `InvalidAccountData`).
    * `cpi b c`: the stake action's account checks and stake-program CPI, run after the nonce is
      consumed (`AccountMismatch`, `InvalidArgument`, `WithdrawerIsBunker`,
      `MissingRequiredSignature`, `IncorrectProgramId`, or the stake program's own error). -/
structure Oracle (T : Sorts) where
  valid : T.Key → Nat → T.Hash → T.Sig → Except Err Bool
  prepare : T.Raw → Except Err (Option T.Key)
  sha : T.Bytes → T.Hash
  parse : T.Bytes → T.Ctx → Except Err (Act T.Raw)
  cpi : T.Bytes → T.Ctx → Except Err Unit

/-! Bitmap and key-array updates. -/

/-- Set bit `i` (`bits | 1 << i`). -/
def setBit (f : Slot → Bool) (i : Slot) : Slot → Bool := fun j => if j = i then true else f j

/-- Only bit `i` (`1 << i`). -/
def onlyBit (i : Slot) : Slot → Bool := fun j => decide (j = i)

/-- No bit (`0`). -/
def noBits : Slot → Bool := fun _ => false

/-- Store key `k` in slot `i`. -/
def setKey {K : Type} (f : Slot → K) (i : Slot) (k : K) : Slot → K :=
  fun j => if j = i then k else f j

/-- `1 ≤ key_count ≤ 3` and `1 ≤ threshold ≤ key_count` (`BadThreshold` otherwise). -/
def boundsOk (threshold keyCount : Nat) : Bool :=
  keyCount != 0 && keyCount ≤ 3 && threshold != 0 && threshold ≤ keyCount

/-- InitBunker (SPEC §6.1) as an initial-state constructor: `BadThreshold` unless the bounds
    hold, else `threshold`, `key_count`, `initializer` set and every other field zero (`zeroKey`,
    `zeroHash` are the all-zero key and hash). Its account checks are not modelled. -/
def init {T : Sorts} (initializer : T.Addr) (threshold keyCount : Nat) (zeroKey : T.Key)
    (zeroHash : T.Hash) : Except Err (State T) :=
  if boundsOk threshold keyCount then
    .ok { initializer, threshold, keyCount, present := noBits, finalized := false,
          pending := false, approvals := noBits, pendingHash := zeroHash, nonce := 0,
          proposalNonce := 0, keys := fun _ => zeroKey }
  else .error (.bunker .badThreshold)

end LeanBunker.Model
