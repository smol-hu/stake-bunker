/-
  LeanBunker.Model.Step — the model's transition function `step`, mirroring the checks of
  `Handlers/{Setup,Vote,Execute}.lean` in their order (so the error returned when several checks
  fail is the real one), from the point where the unmodelled account checks have passed.

  A failed instruction returns `.error` and no state: Solana transactions are atomic.
  `apply` is that transaction semantics (failure = unchanged state), `runs` folds it over a list.
-/
import LeanBunker.Model.State

namespace LeanBunker.Model

variable {T : Sorts}

/-- Fail with bunker error `e`. -/
abbrev fail {α : Type} (e : BunkerError) : Except Err α := .error (.bunker e)

/-- Fail with built-in error `b`. -/
abbrev failB {α : Type} (b : Builtin) : Except Err α := .error (.builtin b)

/-- Number of slots that count toward Execute's quorum:
    `popcount(approvals & key_present & ((1 << key_count) - 1))`. -/
def approvedCount (s : State T) : Nat :=
  (allSlots.filter fun j => s.approvals j && s.present j && decide (j.val < s.keyCount)).length

/-- `Setup.checkSetup` after `checkBunker`: initializer signs (`MissingRequiredSignature`), equals
    the stored one (`IncorrectAuthority`), not finalized (`AlreadyFinalized`). -/
def checkSetup (s : State T) (caller : T.Addr) (signs : Bool) : Except Err Unit :=
  if !signs then failB .missingRequiredSignature
  else if caller ≠ s.initializer then failB .incorrectAuthority
  else if s.finalized then fail .alreadyFinalized
  else .ok ()

/-- `Vote.checkKeyIndex`: `index < 3`, `index < key_count`, slot present
    (`KeyIndexOutOfRange`). Returns the slot. -/
def checkKeyIndex (s : State T) (index : Nat) : Except Err Slot :=
  if h : index < 3 then
    if index < s.keyCount ∧ s.present ⟨index, h⟩ = true then .ok ⟨index, h⟩
    else fail .keyIndexOutOfRange
  else fail .keyIndexOutOfRange

/-- `Setup.installKey`: header and decode (`BadPubkey`), then the prepared key must differ from
    every other present slot (`DuplicateKey`). Returns the prepared key. -/
def installKey (o : Oracle T) (s : State T) (i : Slot) (raw : T.Raw) : Except Err T.Key :=
  match o.prepare raw with
  | .error e => .error e
  | .ok none => fail .badPubkey
  | .ok (some k) =>
    if allSlots.any (fun j => decide (j ≠ i) && s.present j && decide (s.keys j = k)) then
      fail .duplicateKey
    else .ok k

/-- The key action of `runAction`: ReplaceKey (`index < key_count`, `KeyIndexOutOfRange`; then
    `installKey`), SetThreshold (`1 ≤ t ≤ key_count`, `BadThreshold`), stake actions: nothing. -/
def keyAction (o : Oracle T) (s : State T) : Act T.Raw → Except Err (State T)
  | .replaceKey index raw =>
    -- `index < 3` follows from `index < key_count ≤ 3` on every reachable state.
    if h : index < s.keyCount ∧ index < 3 then
      match installKey o s ⟨index, h.2⟩ raw with
      | .ok k => .ok { s with keys := setKey s.keys ⟨index, h.2⟩ k }
      | .error e => .error e
    else fail .keyIndexOutOfRange
  | .setThreshold t =>
    if t = 0 ∨ s.keyCount < t then fail .badThreshold
    else .ok { s with threshold := t }
  | .stake => .ok s

/-- `Execute.runAction`, the shared tail of Execute and ExecuteWithSigs once their authority
    checks passed: parse (tag, account count, decoding), the key action, then `nonce + 1`,
    `pending := 0`, `approvals := 0`, then (stake actions) the CPI. -/
def runAction (o : Oracle T) (s : State T) (action : T.Bytes) (ctx : T.Ctx) :
    Except Err (State T) :=
  match o.parse action ctx with
  | .error e => .error e
  | .ok a =>
    match keyAction o s a with
    | .error e => .error e
    | .ok s1 =>
      let s2 := { s1 with nonce := s.nonce + 1, pending := false, approvals := noBits }
      match a with
      | .stake =>
        match o.cpi action ctx with
        | .error e => .error e
        | .ok () => .ok s2
      | _ => .ok s2

/-- `Execute.verifyEntries`: each entry names a present slot below `key_count`
    (`KeyIndexOutOfRange`) not named before (`seen`, `AlreadyApproved`) and carries a valid
    signature by that slot's key over `(nonce, h)` at the CURRENT nonce (`BadSignature`). -/
def verifyEntries (o : Oracle T) (s : State T) (h : T.Hash) :
    List (Nat × T.Sig) → (Slot → Bool) → Except Err Unit
  | [], _ => .ok ()
  | (index, sig) :: rest, seen =>
    match checkKeyIndex s index with
    | .error e => .error e
    | .ok i =>
      if seen i then fail .alreadyApproved
      else
        match o.valid (s.keys i) s.nonce h sig with
        | .error e => .error e
        | .ok false => fail .badSignature
        | .ok true => verifyEntries o s h rest (setBit seen i)

/-- One instruction. Check order per handler (after the unmodelled account checks):
    * AddKey: `checkSetup`; `index < key_count` (`KeyIndexOutOfRange`); slot empty
      (`KeySlotFilled`); `installKey`. Sets the key and the present bit.
    * Finalize: `checkSetup`; bounds (`BadThreshold`); all `key_count` slots present
      (`MissingKeys`). Sets `finalized`.
    * Propose: finalized (`NotFinalized`); `checkKeyIndex`; same pending hash with the bit set
      (`AlreadyApproved`); signature over `(nonce, hash)` (`BadSignature`). Joins or replaces;
      `proposal_nonce := nonce`.
    * Approve: finalized; pending (`NoPending`); `checkKeyIndex`; bit clear (`AlreadyApproved`);
      signature over `(nonce, pending_hash)` (`BadSignature`). Sets the bit.
    * Execute: finalized; pending; quorum (`InsufficientApprovals`); hash (`HashMismatch`);
      nonce not `u64::MAX` (`ArithmeticOverflow`); `runAction`.
    * ExecuteWithSigs: finalized; `count ≤ key_count` (`InvalidInstructionData`);
      `count ≥ threshold` (`InsufficientApprovals`); nonce not `u64::MAX`; `verifyEntries`;
      `runAction`.
    Every signature check (`BadSignature`) and key preparation (`BadPubkey`) can instead fail
    with the verifier CPI's own error (`Oracle.valid` / `Oracle.prepare` returning `.error`). -/
def step (o : Oracle T) (s : State T) : Instr T → Except Err (State T)
  | .addKey caller signs index raw =>
    match checkSetup s caller signs with
    | .error e => .error e
    | .ok () =>
      -- `index < 3` follows from `index < key_count ≤ 3` on every reachable state.
      if h : index < s.keyCount ∧ index < 3 then
        if s.present ⟨index, h.2⟩ then fail .keySlotFilled
        else
          match installKey o s ⟨index, h.2⟩ raw with
          | .error e => .error e
          | .ok k => .ok { s with keys := setKey s.keys ⟨index, h.2⟩ k,
                                  present := setBit s.present ⟨index, h.2⟩ }
      else fail .keyIndexOutOfRange
  | .finalize caller signs =>
    match checkSetup s caller signs with
    | .error e => .error e
    | .ok () =>
      if !boundsOk s.threshold s.keyCount then fail .badThreshold
      else if !(allSlots.all fun j => !decide (j.val < s.keyCount) || s.present j) then
        fail .missingKeys
      else .ok { s with finalized := true }
  | .propose hash index sig =>
    if !s.finalized then fail .notFinalized
    else
      match checkKeyIndex s index with
      | .error e => .error e
      | .ok i =>
        let same := s.pending && decide (s.pendingHash = hash)
        if same && s.approvals i then fail .alreadyApproved
        else
          match o.valid (s.keys i) s.nonce hash sig with
          | .error e => .error e
          | .ok false => fail .badSignature
          | .ok true =>
            if same then
              .ok { s with approvals := setBit s.approvals i, proposalNonce := s.nonce }
            else
              .ok { s with pending := true, pendingHash := hash, approvals := onlyBit i,
                           proposalNonce := s.nonce }
  | .approve index sig =>
    if !s.finalized then fail .notFinalized
    else if !s.pending then fail .noPending
    else
      match checkKeyIndex s index with
      | .error e => .error e
      | .ok i =>
        if s.approvals i then fail .alreadyApproved
        else
          match o.valid (s.keys i) s.nonce s.pendingHash sig with
          | .error e => .error e
          | .ok false => fail .badSignature
          | .ok true => .ok { s with approvals := setBit s.approvals i }
  | .execute action ctx =>
    if !s.finalized then fail .notFinalized
    else if !s.pending then fail .noPending
    else if approvedCount s < s.threshold then fail .insufficientApprovals
    else if o.sha action ≠ s.pendingHash then fail .hashMismatch
    else if NONCE_MAX ≤ s.nonce then failB .arithmeticOverflow
    else runAction o s action ctx
  | .executeWithSigs entries action ctx =>
    if !s.finalized then fail .notFinalized
    else if s.keyCount < entries.length then failB .invalidInstructionData
    else if entries.length < s.threshold then fail .insufficientApprovals
    else if NONCE_MAX ≤ s.nonce then failB .arithmeticOverflow
    else
      match verifyEntries o s (o.sha action) entries noBits with
      | .error e => .error e
      | .ok () => runAction o s action ctx

/-- Transaction semantics: a failed instruction changes nothing (atomicity). -/
def apply (o : Oracle T) (s : State T) (i : Instr T) : State T :=
  match step o s i with
  | .ok s' => s'
  | .error _ => s

/-- Run a list of transactions, each atomically. -/
def runs (o : Oracle T) (s : State T) : List (Instr T) → State T
  | [] => s
  | i :: rest => runs o (apply o s i) rest

/-- Whether instruction `i` succeeds on `s`. -/
def succeeds (o : Oracle T) (s : State T) (i : Instr T) : Bool :=
  match step o s i with
  | .ok _ => true
  | .error _ => false

/-- How many instructions of `tr`, run from `s`, are executions that succeeded. -/
def execCount (o : Oracle T) (s : State T) : List (Instr T) → Nat
  | [] => 0
  | i :: rest =>
    (if i.isExecution && succeeds o s i then 1 else 0) + execCount o (apply o s i) rest

/-- A state reachable from a successful InitBunker by any sequence of transactions. -/
def Reachable (o : Oracle T) (s : State T) : Prop :=
  ∃ (initializer : T.Addr) (threshold keyCount : Nat) (zk : T.Key) (zh : T.Hash) (s0 : State T)
    (tr : List (Instr T)), init initializer threshold keyCount zk zh = .ok s0 ∧ runs o s0 tr = s

end LeanBunker.Model
