/-
  LeanBunker.Accounts — the serialized input: accounts (duplicates resolved), instruction data,
  program id.
-/
import LeanSVM

open LeanSVM

namespace LeanBunker

/-- Size of the resolved-account array the entrypoint passes to `parseInput` (Withdraw, the
    largest shape, has 8 accounts: bunker, verifier and 6 action accounts). -/
abbrev MAX_ACCOUNTS : UInt64 := 8

/-- Walk the accounts `i, i+1, ...` (`remaining` of them) from `cursor`. For each `i < maxAccts`
    store its resolved view at `views + 8*i`: a non-duplicate entry is its own view, a duplicate
    entry (marker = index of an earlier account) takes that account's view. Entries past
    `maxAccts` are skipped, not stored. Returns the cursor after the last account. -/
def resolveAccounts (views cursor i remaining maxAccts : UInt64) : SolanaM Ptr := do
  if h : remaining = 0 then
    return cursor
  else
    let d ← rawLoadU8 cursor
    if d == ABI.nonDupMarker then
      if i < maxAccts then
        storeU64 views (i * 8) cursor
      let next ← AccountView.nextCursor cursor
      resolveAccounts views next (i + 1) (remaining - 1) maxAccts
    else
      SolanaM.require (d.toUInt64 < i) Err.invalidAccountData
      if i < maxAccts then
        let orig ← loadU64 views (d.toUInt64 * 8)
        storeU64 views (i * 8) orig
      resolveAccounts views (cursor + 8) (i + 1) (remaining - 1) maxAccts
termination_by remaining.toNat
decreasing_by
  all_goals
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hpos : 0 < remaining.toNat := by
      have hne : remaining.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
      omega
    change (remaining - 1).toNat < remaining.toNat
    rw [UInt64.toNat_sub_of_le, h1]
    · omega
    · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- Parse the input: `(account count, instruction data, program id pointer)`, with
    `out[i]` (8 bytes each) = the resolved `AccountView` of account `i` for `i < maxAccts`
    (a duplicate entry resolves to the original account). More accounts than `maxAccts` are
    counted but not stored; callers enforce exact counts where the SPEC asks for them. -/
@[inline] def parseInput (input : Ptr) (out : Ptr) (maxAccts : UInt64) :
    SolanaM (UInt64 × LeanSVM.ByteSlice × Ptr) := do
  let n ← Input.numAccounts input
  let after ← resolveAccounts out (Input.firstAccount input) 0 n maxAccts
  let ixLen ← loadU64 after 0
  let ixPtr := after + 8
  return (n, { ptr := ixPtr, len := ixLen }, ixPtr + ixLen)

end LeanBunker
