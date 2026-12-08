/-
  LeanBunker.Signer — the bunker PDA's 4-seed signer `[b"bunker", initializer, bunker_id, [bump]]`
  and the PDA-signed system program CPIs that create the bunker account.

  C ABI (`sol_invoke_signed_c`): `SolSignerSeedC` = `[addr, len]` (16 B),
  `SolSignerSeedsC` = `[seeds_addr, seeds_len]` (16 B); both arrays are written by lean-svm's
  `CPI.writePdaSignerSeeds4`.
-/
import LeanSVM

open LeanSVM
open LeanSVM.CPI

namespace LeanBunker

/-- Bytes `writeBunkerSigner` uses: `"bunker"` (8, padded) + `writePdaSignerSeeds4`'s 80
    (4 seeds, 64, then 1 signer, 16). -/
abbrev SIGNER_BUF_LEN : UInt64 := 88
/-- Offset of the 4-entry `SolSignerSeedC` array inside the signer buffer. -/
abbrev SIGNER_SEEDS_OFF : UInt64 := 8
/-- Offset of the 1-entry `SolSignerSeedsC` array inside the signer buffer. Doc-only (no code
    uses it; the frame proofs' simp set names it): must equal `SIGNER_SEEDS_OFF + 64`, where
    `writePdaSignerSeeds4` puts the array it returns. -/
abbrev SIGNER_SIGNERS_OFF : UInt64 := 72

/-- Write the bunker signer into `buf` (`SIGNER_BUF_LEN` bytes): seeds `b"bunker"`, the 32 bytes
    at `initializerPtr`, the 32 bytes at `bunkerIdPtr`, the 1 byte at `bumpPtr`. The seed and
    signer arrays are lean-svm's `writePdaSignerSeeds4` at `buf + SIGNER_SEEDS_OFF`. Returns the
    `SolSignerSeedsC*` (1 signer of 4 seeds); its seed array (`buf + SIGNER_SEEDS_OFF`) also serves
    `sol_create_program_address` / `sol_try_find_program_address` (first 3 seeds). -/
@[noinline] def writeBunkerSigner (buf : Ptr) (initializerPtr bunkerIdPtr bumpPtr : Ptr) :
    SolanaM Ptr := do
  storeU32 buf 0 0x6b6e7562 -- "bunk"
  storeU16 buf 4 0x7265     -- "er"
  writePdaSignerSeeds4 (buf + SIGNER_SEEDS_OFF) buf 6 initializerPtr 32 bunkerIdPtr 32 bumpPtr 1

/-- System `CreateAccount { lamports, space, owner }` from `payer` (signs) to the PDA `pda`,
    which signs through `signers` (a `SolSignerSeedsC*` from `writeBunkerSigner`). -/
@[noinline] def systemCreateAccountSigned (sysProg payer pda : AccountView)
    (lamports space : UInt64) (ownerPtr signers : Ptr) : SolanaM Unit := do
  -- 40 ix + 32 metas + 112 infos + 56 data (52 used) = 240 bytes
  let buf ← stackAlloc 240
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  storeU32 data 0 0
  storeU64 data 4 lamports
  storeU64 data 12 space
  pubkeyCopy (data + 20) ownerPtr
  writeMeta metas        payer 1 1
  writeMeta (metas + 16) pda   1 1
  writeAccountInfo infos        payer
  writeAccountInfo (infos + 56) pda
  writeInstruction buf (AccountView.keyPtr sysProg) metas 2 data 52
  let rc ← sysInvokeSignedC buf infos 2 signers 1
  SolanaM.require (rc == 0) rc

/-- System `Allocate { space }` for the PDA `pda`, signed through `signers`. -/
@[noinline] def systemAllocateSigned4 (sysProg pda : AccountView) (space : UInt64)
    (signers : Ptr) : SolanaM Unit := do
  -- 40 ix + 16 meta + 56 info + 16 data (12 used) = 128 bytes
  let buf ← stackAlloc 128
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  storeU32 data 0 8
  storeU64 data 4 space
  writeMeta metas pda 1 1
  writeAccountInfo infos pda
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  let rc ← sysInvokeSignedC buf infos 1 signers 1
  SolanaM.require (rc == 0) rc

/-- System `Assign { owner }` for the PDA `pda`, signed through `signers`. -/
@[noinline] def systemAssignSigned4 (sysProg pda : AccountView) (ownerPtr : Ptr)
    (signers : Ptr) : SolanaM Unit := do
  -- 40 ix + 16 meta + 56 info + 40 data (36 used) = 152 bytes
  let buf ← stackAlloc 152
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  storeU32 data 0 1
  pubkeyCopy (data + 4) ownerPtr
  writeMeta metas pda 1 1
  writeAccountInfo infos pda
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 36
  let rc ← sysInvokeSignedC buf infos 1 signers 1
  SolanaM.require (rc == 0) rc

end LeanBunker
