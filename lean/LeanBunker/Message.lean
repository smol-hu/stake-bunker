/-
  LeanBunker.Message — the 119-byte approval message every Falcon signature is made over
  (SPEC §4, `core/src/message.rs`):

    b"stake-bunker v1" (15) ‖ program_id (32) ‖ bunker (32) ‖ nonce u64 LE (8) ‖ action_hash (32)
-/
import LeanSVM

open LeanSVM

namespace LeanBunker.Message

/-- Approval message length and field offsets (SPEC §4). -/
abbrev APPROVAL_MSG_LEN : UInt64 := 119
abbrev MSG_OFF_PROGRAM_ID : UInt64 := 15
abbrev MSG_OFF_BUNKER : UInt64 := 47
abbrev MSG_OFF_NONCE : UInt64 := 79
abbrev MSG_OFF_HASH : UInt64 := 87

/-- Write the approval message for (`progId`, `bunkerKey`, `nonce`, `hash`) to `out[0..119)`.
    The domain `b"stake-bunker v1"` is stored as LE words: `"stake-bu"`, `"nker"`, `" v"`, `"1"`. -/
@[noinline] def writeApprovalMessage (out progId bunkerKey : Ptr) (nonce : UInt64) (hash : Ptr) :
    SolanaM Unit := do
  storeU64 out 0 0x75622d656b617473
  storeU32 out 8 0x72656b6e
  storeU16 out 12 0x7620
  storeU8 out 14 0x31
  pubkeyCopy (out + MSG_OFF_PROGRAM_ID) progId
  pubkeyCopy (out + MSG_OFF_BUNKER) bunkerKey
  storeU64 out MSG_OFF_NONCE nonce
  pubkeyCopy (out + MSG_OFF_HASH) hash

end LeanBunker.Message
