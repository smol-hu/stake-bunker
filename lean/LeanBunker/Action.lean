/-
  LeanBunker.Action — strict decoding of an encoded action (SPEC §7, `core/src/action.rs`).

  The action bytes are read in place from the instruction data: `ActionView` holds only scalars
  and pointers into those bytes (no heap, no copy of the 897-byte key), the same zero-copy reading
  as the Rust hand parser in `program/src/processor/execute.rs`.

  | tag | variant             | fields after the tag                                        | length   |
  |-----|---------------------|-------------------------------------------------------------|----------|
  | 0   | Withdraw            | `stake[32] recipient[32] lamports:u64`                      | 73       |
  | 1   | AuthorizeWithdrawer | `stake[32] new_withdrawer[32]`                              | 65       |
  | 2   | SetLockup           | `stake[32] unix_ts:Option<i64> epoch:Option<u64> custodian:Option<[32]>` | 36 to 84 |
  | 3   | ReplaceKey          | `index:u8 raw_pk[897]`                                      | 899      |
  | 4   | SetThreshold        | `threshold:u8`                                              | 2        |

  `Option<T>` is `0x00` (None) or `0x01 ‖ T` (Some).
-/
import LeanSVM
import LeanBunker.Handlers.Setup

open LeanSVM

namespace LeanBunker

/-- One decoded action. `tag` picks the variant; only that variant's fields are meaningful, the
    others are 0 / `false`. Pointers point into the action bytes. -/
structure ActionView where
  tag : UInt8
  /-- Withdraw, AuthorizeWithdrawer, SetLockup: the stake account (32 bytes). -/
  stake : Ptr := 0
  /-- Withdraw: the recipient; AuthorizeWithdrawer: the new withdrawer (32 bytes). -/
  target : Ptr := 0
  /-- Withdraw: lamports. -/
  lamports : UInt64 := 0
  /-- SetLockup: `unix_timestamp` (i64 bits), present iff `hasUnixTs`. -/
  hasUnixTs : Bool := false
  unixTs : UInt64 := 0
  /-- SetLockup: `epoch`, present iff `hasEpoch`. -/
  hasEpoch : Bool := false
  epoch : UInt64 := 0
  /-- SetLockup: the new custodian (32 bytes), present iff `hasCustodian`. -/
  hasCustodian : Bool := false
  custodian : Ptr := 0
  /-- ReplaceKey: the slot and the raw key (897 bytes). -/
  index : UInt8 := 0
  rawPk : Ptr := 0
  /-- SetThreshold: the new threshold. -/
  threshold : UInt8 := 0

namespace Action

abbrev TAG_WITHDRAW : UInt8 := 0
abbrev TAG_AUTHORIZE_WITHDRAWER : UInt8 := 1
abbrev TAG_SET_LOCKUP : UInt8 := 2
abbrev TAG_REPLACE_KEY : UInt8 := 3
abbrev TAG_SET_THRESHOLD : UInt8 := 4

/-- Encoded lengths of the fixed-size variants (tag included). -/
abbrev WITHDRAW_LEN : UInt64 := 73
abbrev AUTHORIZE_WITHDRAWER_LEN : UInt64 := 65
abbrev REPLACE_KEY_LEN : UInt64 := 2 + RAW_PUBKEY_LEN
abbrev SET_THRESHOLD_LEN : UInt64 := 2

/-- Read an `Option` of `size` bytes at offset `off` of `p[0..len)`: `(present, offset of the
    value, offset after it)`. `InvalidInstructionData` if the flag is missing, is not 0 or 1, or
    the value is cut short. -/
@[inline] def takeOpt (p len off size : UInt64) : SolanaM (Bool × UInt64 × UInt64) := do
  SolanaM.require (off < len) Err.invalidInstructionData
  let flag ← loadU8 p off
  if flag == 0 then
    return (false, 0, off + 1)
  SolanaM.require (flag == 1 && off + 1 + size <= len) Err.invalidInstructionData
  return (true, off + 1, off + 1 + size)

/-- Strict SPEC §7 decoding of the action bytes `p[0..len)`: exactly the byte strings
    `core::Action::encode` produces. Unknown tag, short input, an Option flag other than 0 or 1,
    or trailing bytes fail `InvalidInstructionData`. -/
@[inline] def decode (p : Ptr) (len : UInt64) : SolanaM ActionView := do
  SolanaM.require (len >= 1) Err.invalidInstructionData
  let tag ← loadU8 p 0
  if tag == TAG_WITHDRAW then
    SolanaM.require (len == WITHDRAW_LEN) Err.invalidInstructionData
    let lamports ← loadU64 p 65
    return { tag, stake := p + 1, target := p + 33, lamports }
  else if tag == TAG_AUTHORIZE_WITHDRAWER then
    SolanaM.require (len == AUTHORIZE_WITHDRAWER_LEN) Err.invalidInstructionData
    return { tag, stake := p + 1, target := p + 33 }
  else if tag == TAG_SET_LOCKUP then
    let (hasUnixTs, tsOff, o1) ← takeOpt p len 33 8
    let (hasEpoch, epOff, o2) ← takeOpt p len o1 8
    let (hasCustodian, cuOff, o3) ← takeOpt p len o2 32
    SolanaM.require (o3 == len) Err.invalidInstructionData
    let unixTs ← if hasUnixTs then loadU64 p tsOff else pure 0
    let epoch ← if hasEpoch then loadU64 p epOff else pure 0
    let custodian := if hasCustodian then p + cuOff else 0
    return { tag, stake := p + 1, hasUnixTs, unixTs, hasEpoch, epoch, hasCustodian, custodian }
  else if tag == TAG_REPLACE_KEY then
    SolanaM.require (len == REPLACE_KEY_LEN) Err.invalidInstructionData
    let index ← loadU8 p 1
    return { tag, index, rawPk := p + 2 }
  else if tag == TAG_SET_THRESHOLD then
    SolanaM.require (len == SET_THRESHOLD_LEN) Err.invalidInstructionData
    let threshold ← loadU8 p 1
    return { tag, threshold }
  else
    SolanaM.fail Err.invalidInstructionData

end Action

end LeanBunker
