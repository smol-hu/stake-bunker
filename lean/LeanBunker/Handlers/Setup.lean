/-
  LeanBunker.Handlers.Setup — InitBunker (tag 0), AddKey (tag 1), Finalize (tag 2).

  Same checks, in the same order and with the same errors, as SPEC §6.1 and the Rust
  `program/src/processor/setup.rs`. The one difference: AddKey takes the pinned `falcon-verify`
  program as a third account (`initializer, bunker, verifier`) and prepares the key over CPI.

  Every handler gets `views` (resolved `AccountView`s, 8 bytes each), the account count `n`, the
  whole instruction data `ix[0..ixLen)` (tag included) and the program id pointer.
-/
import LeanSVM
import LeanBunker.Consts
import LeanBunker.Errors
import LeanBunker.State
import LeanBunker.Signer
import LeanBunker.Verifier

open LeanSVM
open LeanSVM.CPI

namespace LeanBunker

/-- Raw Falcon-512 public key length and header byte (SPEC §2). -/
abbrev RAW_PUBKEY_LEN : UInt64 := 897
abbrev PUBKEY_HEADER : UInt8 := 0x09

/-- Pinocchio 0.12 `Rent::try_minimum_balance`: `(128 + len) * lamports_per_byte`, where
    `lamports_per_byte` is the sysvar's first `u64` and must be at most this. -/
abbrev ACCOUNT_STORAGE_OVERHEAD : UInt64 := 128
abbrev MAX_LAMPORTS_PER_BYTE : UInt64 := 1759197129867

/-- Rent-exempt minimum for the bunker account, as the Rust program computes it
    (`Rent::get()?.try_minimum_balance(Bunker::LEN)?`). -/
@[noinline] def bunkerRentMinimum : SolanaM UInt64 := do
  let rent ← stackAlloc 24
  let rc ← getRent rent
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  let perByte ← loadU64 rent 0
  SolanaM.require (perByte <= MAX_LAMPORTS_PER_BYTE) Err.invalidArgument
  return (ACCOUNT_STORAGE_OVERHEAD + BUNKER_LEN) * perByte

/-- InitBunker. Accounts: payer (s,w), initializer (s), bunker (w), system program.
    Data after the tag: `bunker_id[32] threshold:u8 key_count:u8`. -/
@[noinline] def initBunker (views n ixPtr ixLen progId : UInt64) : SolanaM Unit := do
  -- signer buffer (88) + derived address (32) + bump (8) = 128 bytes
  let buf ← stackAlloc (SIGNER_BUF_LEN + 40)
  SolanaM.require (n >= 4) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 35) Err.invalidInstructionData
  let payer ← loadU64 views 0
  let initializer ← loadU64 views 8
  let bunker ← loadU64 views 16
  let sysProg ← loadU64 views 24
  let bunkerId := ixPtr + 1
  let threshold ← loadU8 ixPtr 33
  let keyCount ← loadU8 ixPtr 34

  let payerSigns ← AccountView.isSigner payer
  let payerWritable ← AccountView.isWritable payer
  let initSigns ← AccountView.isSigner initializer
  SolanaM.require (payerSigns && payerWritable && initSigns) Err.missingRequiredSignature
  let bunkerWritable ← AccountView.isWritable bunker
  SolanaM.require bunkerWritable Err.invalidArgument
  let isSystem ← keyIs (AccountView.keyPtr sysProg) SYSTEM_PROGRAM_ID
  SolanaM.require isSystem Err.incorrectProgramId
  unless keyCount != 0 && keyCount.toUInt64 <= MAX_KEYS && threshold != 0 && threshold <= keyCount do
    fail .badThreshold

  -- The address is fully determined by (initializer, bunker_id): reject anything else.
  let addr := buf + SIGNER_BUF_LEN
  let bumpPtr := addr + 32
  let signers ← writeBunkerSigner buf (AccountView.keyPtr initializer) bunkerId bumpPtr
  let rcFind ← tryFindProgramAddress (buf + SIGNER_SEEDS_OFF) 3 progId addr bumpPtr
  SolanaM.require (rcFind == 0) Err.invalidSeeds
  let atPda ← pubkeyEq addr (AccountView.keyPtr bunker)
  unless atPda do fail .accountMismatch
  -- Never re-initialise: an account we already own (or that holds data) is taken.
  let ours ← pubkeyEq (AccountView.ownerPtr bunker) progId
  let len ← AccountView.dataLen bunker
  SolanaM.require (!ours && len == 0) Err.accountAlreadyInitialized
  let systemOwned ← keyIs (AccountView.ownerPtr bunker) SYSTEM_PROGRAM_ID
  SolanaM.require systemOwned Err.illegalOwner

  let need ← bunkerRentMinimum
  let balance ← AccountView.lamports bunker
  if balance == 0 then
    systemCreateAccountSigned sysProg payer bunker need BUNKER_LEN progId signers
  else
    -- Pre-funded address: CreateAccount would fail, so top up, allocate and assign instead
    -- (otherwise a 1-lamport transfer would block setup).
    if balance < need then
      systemTransfer sysProg payer bunker (need - balance)
    systemAllocateSigned4 sysProg bunker BUNKER_LEN signers
    systemAssignSigned4 sysProg bunker progId signers

  -- The system program just allocated `BUNKER_LEN` zero bytes owned by us.
  let newLen ← AccountView.dataLen bunker
  SolanaM.require (newLen == BUNKER_LEN) Err.invalidAccountData
  let d := AccountView.dataPtr bunker
  let bump ← loadU8 bumpPtr 0
  storeU8 d OFF_DISC DISCRIMINATOR
  storeU8 d OFF_BUMP bump
  storeU8 d OFF_THRESHOLD threshold
  storeU8 d OFF_KEY_COUNT keyCount
  pubkeyCopy (d + OFF_INITIALIZER) (AccountView.keyPtr initializer)
  pubkeyCopy (d + OFF_BUNKER_ID) bunkerId

/-- AddKey/Finalize account and phase checks, in order: initializer signs
    (`MissingRequiredSignature`), `checkBunker`, stored initializer equals it
    (`IncorrectAuthority`), not finalized (`AlreadyFinalized`). -/
@[noinline] def checkSetup (initializer bunker : AccountView) (progId : Ptr) : SolanaM Unit := do
  let signs ← AccountView.isSigner initializer
  SolanaM.require signs Err.missingRequiredSignature
  checkBunker bunker progId
  let d := AccountView.dataPtr bunker
  let same ← pubkeyEq (d + OFF_INITIALIZER) (AccountView.keyPtr initializer)
  SolanaM.require same ERR_INCORRECT_AUTHORITY
  let finalized ← loadU8 d OFF_FINALIZED
  if finalized == 1 then fail .alreadyFinalized

/-- Whether slot `i` is present (bit `i` of `present`), is not slot `index`, and holds the same
    1024 bytes as slot `index`. -/
@[noinline] def sameAsOtherSlot (d index i present : UInt64) : SolanaM Bool := do
  let res ← stackAlloc 8
  if i == index || (present >>> i) &&& 1 == 0 then
    return false
  sysMemcmp (d + OFF_KEYS + i * KEY_LEN) (d + OFF_KEYS + index * KEY_LEN) KEY_LEN res
  let r ← loadU32 res 0
  return r == 0

/-- Validate the raw key at `raw` (header `BadPubkey`, decodable `BadPubkey`), prepare it straight
    into slot `index` of the bunker data `d`, and reject it if it equals any other present slot
    (`DuplicateKey`). Does not touch `key_present`; `index` must already be `< key_count`. Shared
    with Execute(ReplaceKey). A failure reverts the slot write with the transaction. -/
@[noinline] def installKey (verifier : AccountView) (d index raw : UInt64) : SolanaM Unit := do
  let header ← loadU8 raw 0
  unless header == PUBKEY_HEADER do fail .badPubkey
  let decoded ← cpiPrepare verifier raw (d + OFF_KEYS + index * KEY_LEN)
  unless decoded do fail .badPubkey
  let presentByte ← loadU8 d OFF_KEY_PRESENT
  let present := presentByte.toUInt64
  let dup0 ← sameAsOtherSlot d index 0 present
  let dup1 ← sameAsOtherSlot d index 1 present
  let dup2 ← sameAsOtherSlot d index 2 present
  if dup0 || dup1 || dup2 then fail .duplicateKey

/-- AddKey. Accounts: initializer (s), bunker (w), verifier. Data after the tag:
    `index:u8 raw_pk[897]`. -/
@[noinline] def addKey (views n ixPtr ixLen progId : UInt64) : SolanaM Unit := do
  SolanaM.require (n >= 3) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 2 + RAW_PUBKEY_LEN) Err.invalidInstructionData
  let initializer ← loadU64 views 0
  let bunker ← loadU64 views 8
  let verifier ← loadU64 views 16
  checkVerifier verifier
  checkSetup initializer bunker progId
  let d := AccountView.dataPtr bunker
  let indexByte ← loadU8 ixPtr 1
  let index := indexByte.toUInt64
  let keyCount ← loadU8 d OFF_KEY_COUNT
  if index >= keyCount.toUInt64 then fail .keyIndexOutOfRange
  let presentByte ← loadU8 d OFF_KEY_PRESENT
  let bit := (1 : UInt64) <<< index
  if presentByte.toUInt64 &&& bit != 0 then fail .keySlotFilled
  installKey verifier d index (ixPtr + 2)
  storeU8 d OFF_KEY_PRESENT (presentByte.toUInt64 ||| bit).toUInt8

/-- Finalize. Accounts: initializer (s), bunker (w). No data after the tag. -/
@[noinline] def finalize (views n _ixPtr ixLen progId : UInt64) : SolanaM Unit := do
  SolanaM.require (n >= 2) Err.notEnoughAccountKeys
  SolanaM.require (ixLen == 1) Err.invalidInstructionData
  let initializer ← loadU64 views 0
  let bunker ← loadU64 views 8
  checkSetup initializer bunker progId
  let d := AccountView.dataPtr bunker
  let threshold ← loadU8 d OFF_THRESHOLD
  let keyCount ← loadU8 d OFF_KEY_COUNT
  unless keyCount != 0 && keyCount.toUInt64 <= MAX_KEYS && threshold != 0 && threshold <= keyCount do
    fail .badThreshold
  let all := ((1 : UInt64) <<< keyCount.toUInt64) - 1
  let present ← loadU8 d OFF_KEY_PRESENT
  unless present.toUInt64 &&& all == all do fail .missingKeys
  storeU8 d OFF_FINALIZED 1

end LeanBunker
