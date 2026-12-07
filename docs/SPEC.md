# stake-bunker v1 specification

> **Unaudited. Devnet demo only. Do not use with real funds.**

Status: frozen for v1, as deployed on devnet with program id `9e8LwVFWLR71rLi1yBCRnfiKHAZap9H4AfSLVkhn9ANC` (how to check that the deployed binary is this source: `docs/DEMO.md`, "Verify the deployment"). Revision 2026-12-07b: execution nonce (section 5), adopted after the pre-publication security review.
This document is normative. Where it and the code disagree, that is a bug in one of them; report it.
The invariant numbers (I1, I2, ...) are stable: later proofs and tests refer to them. New invariants are appended; numbers are never reused.

Words: MUST / MUST NOT are requirements on the program. "Fails" means the instruction returns an error and, because Solana transactions are atomic, no account changes persist.

## 1. Model

A **bunker** is an account owned by the stake-bunker program at a program-derived address (PDA). It stores up to 3 Falcon-512 public keys, a threshold `t`, a nonce and at most one pending proposal.

The bunker's address is set as the **lockup custodian** of native stake accounts whose lockup is `unix_timestamp = i64::MAX, epoch = u64::MAX`. While that lockup is in force, the native stake program requires the custodian's signature for `Withdraw`, `Authorize(Withdrawer)` and `SetLockup`. The program produces that signature (via `invoke_signed`) only after at least `t` distinct registered Falcon keys approved the exact action.

The stake account's withdraw key stays an ordinary Ed25519 key. `Withdraw` and `Authorize(Withdrawer)` need **both** the quorum and the withdraw key's signature. `SetLockup` needs only the custodian (the quorum), as the native stake program defines.

## 2. Constants

| name | value |
|---|---|
| domain | `b"stake-bunker v1"` (15 bytes) |
| `MAX_KEYS` | 3 |
| raw Falcon-512 public key | 897 bytes, first byte `0x09` |
| prepared key (stored) | 1024 bytes (the verifier crate's NTT form) |
| signature field | 666 bytes (`FALCON_512_SIGNATURE_LEN`) |
| PDA seed prefix | `b"bunker"` |
| account discriminator | `1` |
| `Bunker::LEN` | 3192 bytes |
| stake program | `Stake11111111111111111111111111111111111111` |

Falcon format: NIST round-3 Falcon-512, standard SHAKE256 (not the TurboSHAKE variant), as implemented by the `solana-falcon512` 0.2 crate (verification) and `pqcrypto-falcon` 0.4 / PQClean (signing). A signature is the compressed signature (header byte `0x39`), right-padded with zero bytes to 666 bytes. A signature longer than 666 bytes cannot be submitted; the CLI signs again until it gets one that fits.

## 3. Bunker account

Fixed size, little-endian, alignment 1, no padding (`program/src/state.rs`; compile-time asserts pin every offset).

| offset | size | field | meaning |
|---|---|---|---|
| 0 | 1 | `discriminator` | always `1` |
| 1 | 1 | `bump` | PDA bump |
| 2 | 1 | `finalized` | `0` setup phase, `1` finalized |
| 3 | 1 | `threshold` | `t` |
| 4 | 1 | `key_count` | `n`, number of key slots in use |
| 5 | 1 | `key_present` | bitmap: bit `i` set = slot `i` holds a key |
| 6 | 1 | `pending` | `1` if a proposal is pending |
| 7 | 1 | `approvals` | bitmap: bit `i` set = slot `i` approved the pending proposal |
| 8 | 32 | `initializer` | the key that created the bunker |
| 40 | 32 | `bunker_id` | caller-chosen id |
| 72 | 8 | `nonce` | u64 LE, the execution nonce: every signature is made at this value |
| 80 | 32 | `pending_hash` | `sha256(action_bytes)` of the pending proposal |
| 112 + 1024·k | 1024 | `keys[k]`, k = 0, 1, 2 | prepared Falcon-512 public key of slot `k` (zeros if empty) |
| 3184 | 8 | `proposal_nonce` | u64 LE, the nonce the pending proposal was signed at; always equal to `nonce` while a proposal is pending (kept for layout stability, carries no extra information) |

**Address.** The bunker lives at `PDA([b"bunker", initializer, bunker_id], program_id)` with the stored `bump`. Binding `initializer` means no one else can create (front-run or squat) a bunker at an address someone else derives. Every instruction after InitBunker re-derives the address from the stored `initializer`, `bunker_id` and `bump` and fails with `AccountMismatch` if it differs from the account passed.

## 4. Approval message

```
msg = b"stake-bunker v1" (15) ‖ program_id (32) ‖ bunker (32) ‖ nonce u64 LE (8) ‖ action_hash (32)     = 119 bytes
action_hash = sha256(action_bytes)
```

Offsets: domain 0..15, program_id 15..47, bunker 47..79, nonce 79..87, action_hash 87..119 (`core/src/message.rs`). The signature is verified against the key stored in the named slot.

## 5. Nonce rule (execution nonce)

The bunker has one counter, `nonce`. Every signature, on every path, is made over the current value N. Only executions move it.

- **Propose** verifies over N. It does not change `nonce`. It sets `proposal_nonce = N`.
- **Approve** verifies over `(N, pending_hash)`. It changes neither field.
- **Execute** on success sets `nonce = N + 1` and clears the pending proposal.
- **ExecuteWithSigs** verifies every signature over N; on success sets `nonce = N + 1` and clears any pending proposal.
- No other instruction writes `nonce` or `proposal_nonce`. `nonce + 1` overflowing fails with `ArithmeticOverflow`.

Consequences:

- A signature is a role-less approval of `(N, action_hash)` by one key. The same signature works as that key's Approve, as its same-hash Propose, or as an entry of an ExecuteWithSigs; the nonce is the only thing that separates one use from another.
- Every signature made at N dies when N moves, that is, at the next successful execution of anything. So no signature is ever accepted by two executions, and no action executes twice from the same signatures.
- Until then, signatures stay valid. Signatures for a proposal that was replaced can be landed again (by anyone who saw them) and the proposal revived; there is no cancel instruction. To kill outstanding signatures, the quorum executes something, for example SetThreshold to the current threshold.
- A single key cannot invalidate signatures collected by others: its Propose replaces the pending proposal but leaves N unchanged, so an ExecuteWithSigs carrying `threshold` signatures at N still executes.

(Before 2026-12-07 Propose consumed the nonce. That let one key holder stall the bunker forever; the security review found it and v1 was changed before publication.)

## 6. Instructions

The first data byte is the tag; all integers are little-endian. "(s)" = must sign, "(w)" = must be writable. Accounts beyond those listed are **ignored** for tags 0–4 and **rejected** for tags 5–6 (section 6.3).

### 6.1 Setup

| tag | name | data after tag | accounts |
|---|---|---|---|
| 0 | InitBunker | `bunker_id[32] threshold:u8 key_count:u8` (exactly 34 bytes) | payer (s,w), initializer (s), bunker (w), system program |
| 1 | AddKey | `index:u8 raw_pk[897]` (exactly 898 bytes) | initializer (s), bunker (w) |
| 2 | Finalize | none (exactly 0 bytes) | initializer (s), bunker (w) |

- **InitBunker** requires `1 ≤ key_count ≤ 3` and `1 ≤ threshold ≤ key_count` (`BadThreshold`), the bunker account at the PDA of `(initializer, bunker_id)` (`AccountMismatch`), not yet owned by the program and with no data (`AccountAlreadyInitialized`), owned by the system program (`IllegalOwner`). It creates the account (rent-exempt, `LEN` bytes, owner = program). If the address was pre-funded, it tops up, allocates and assigns instead, so a lamport transfer to the address cannot block setup. Result: `discriminator = 1`, `bump`, `threshold`, `key_count`, `initializer`, `bunker_id` set; everything else zero.
- **AddKey** requires: initializer signs (`MissingRequiredSignature`), bunker writable (`InvalidArgument`) and owned by the program (`IllegalOwner`), valid layout (`InvalidAccountData`), correct address (`AccountMismatch`), `initializer` equal to the stored one (`IncorrectAuthority`), not finalized (`AlreadyFinalized`), `index < key_count` (`KeyIndexOutOfRange`), slot empty (`KeySlotFilled`), `raw_pk[0] == 0x09` and a decodable key (`BadPubkey`), and the prepared key different from every other present slot (`DuplicateKey`). It stores the prepared key and sets bit `index` of `key_present`.
- **Finalize**: same signer, account and phase checks as AddKey; `1 ≤ threshold ≤ key_count ≤ 3` (`BadThreshold`); all `key_count` slots present (`MissingKeys`). Sets `finalized = 1`.

### 6.2 Voting

| tag | name | data after tag | accounts |
|---|---|---|---|
| 3 | Propose | `action_hash[32] key_index:u8 sig[666]` (exactly 699 bytes) | bunker (w) |
| 4 | Approve | `key_index:u8 sig[666]` (exactly 667 bytes) | bunker (w) |

No Solana signer is required: the authority is the Falcon signature. Both require the bunker writable (`InvalidArgument`), owned by the program (`IllegalOwner`), valid layout, correct address (`AccountMismatch`) and finalized (`NotFinalized`), and `key_index < key_count` with that slot present (`KeyIndexOutOfRange`).

- **Propose**: if `action_hash` is already the pending hash and bit `key_index` of `approvals` is set, it fails with `AlreadyApproved`. It verifies `sig` by `keys[key_index]` over `msg(program_id, bunker, nonce, action_hash)` (`BadSignature`). Then: if `action_hash` is the pending hash, it sets bit `key_index` of `approvals` (the proposer joins the existing proposal); otherwise it sets `pending = 1`, `pending_hash = action_hash`, `approvals = 1 << key_index`, discarding any earlier pending proposal and its approvals. In both cases `proposal_nonce = nonce`; `nonce` does not change. There is no cancel instruction (section 5).
- **Approve** requires `pending == 1` (`NoPending`) and bit `key_index` of `approvals` clear (`AlreadyApproved`), verifies `sig` over `msg(program_id, bunker, nonce, pending_hash)` (`BadSignature`), then sets that bit. `nonce` does not change.

### 6.3 Execution

| tag | name | data after tag | accounts |
|---|---|---|---|
| 5 | Execute | `action_bytes` | bunker (w), then the action's accounts (table below) |
| 6 | ExecuteWithSigs | `count:u8`, then `count` × `[key_index:u8 sig[666]]`, then `action_bytes` | bunker (w), then the action's accounts |

Both require the bunker writable, owned by the program, valid layout, correct address and finalized (as Propose).

**Execute** requires, in this order: `pending == 1` (`NoPending`); `popcount(approvals & key_present & ((1 << key_count) - 1)) ≥ threshold` (`InsufficientApprovals`); `sha256(action_bytes) == pending_hash` (`HashMismatch`). Then it runs the action (below), sets `nonce = nonce + 1` (`ArithmeticOverflow` at `u64::MAX`), `pending = 0`, `approvals = 0`.

**ExecuteWithSigs** (sent as a v1 transaction, up to 4096 bytes) requires: the data holds at least `count · 667` bytes after `count` (`InvalidInstructionData`); `count ≤ key_count` (`InvalidInstructionData`); `count ≥ threshold` (`InsufficientApprovals`); for every entry, `key_index` names a present slot below `key_count` (`KeyIndexOutOfRange`), no slot appears twice (`AlreadyApproved`), and `sig` verifies over `msg(program_id, bunker, nonce, sha256(action_bytes))` at the current nonce (`BadSignature`). Then it runs the action, sets `nonce = nonce + 1`, `pending = 0`, `approvals = 0`.

**Accounts per action** (after the bunker). The count is exact: fewer fails with `NotEnoughAccountKeys`, more with `InvalidAccountData`.

| action | accounts after bunker |
|---|---|
| Withdraw | stake (w), recipient (w), clock sysvar, stake_history sysvar, withdrawer (s), stake program |
| AuthorizeWithdrawer | stake (w), clock sysvar, withdrawer (s), stake program |
| SetLockup | stake (w), stake program |
| ReplaceKey | none |
| SetThreshold | none |

For the stake actions: the stake (and recipient) account MUST be the one named in the action bytes (`AccountMismatch`) and writable (`InvalidArgument`); the sysvars MUST be the real clock / stake_history ids (`InvalidArgument`); the program account MUST be the stake program (`IncorrectProgramId`); the withdrawer MUST sign (`MissingRequiredSignature`). The program does not check that the withdrawer is the stake's actual withdraw key; the stake program does.

**What each action does.**

| action | effect |
|---|---|
| Withdraw | CPI stake `Withdraw(lamports)`, accounts `[stake w, recipient w, clock, stake_history, withdrawer s, bunker s]` (bunker = custodian) |
| AuthorizeWithdrawer | fails with `WithdrawerIsBunker` if `new_withdrawer` is the bunker address; else CPI stake `Authorize(new_withdrawer, Withdrawer)`, accounts `[stake w, clock, withdrawer s, bunker s]` |
| SetLockup | CPI stake `SetLockup(LockupArgs{unix_timestamp, epoch, custodian})`, accounts `[stake w, bunker s]` |
| ReplaceKey | `index < key_count` (`KeyIndexOutOfRange`); same key checks as AddKey (`BadPubkey`, `DuplicateKey` against the other present slots); stores the prepared key in slot `index` |
| SetThreshold | `1 ≤ threshold ≤ key_count` (`BadThreshold`); stores it |

Every value the CPI uses (stake, recipient, lamports, new withdrawer, lockup fields) comes from the hashed action bytes. The bunker PDA signs with seeds `[b"bunker", initializer, bunker_id, [bump]]` taken from the stored fields. The nonce is consumed and the pending proposal cleared before the CPI; if the CPI fails, the transaction reverts, so the proposal is still pending and the nonce unchanged afterwards.

Migration and unlock are both SetLockup: `custodian = Some(new)` moves custody (for example to a v2 program's bunker); `unix_timestamp = Some(0), epoch = Some(0), custodian = None` ends the lockup and keeps the bunker as the (now powerless) custodian.

## 7. Action encoding

Tag byte, then fields, no padding, integers little-endian. `Option<T>` is `0x00` (None) or `0x01 ‖ T` (Some). Shared by the program and the CLI (`core/src/action.rs`).

| tag | variant | fields | total length |
|---|---|---|---|
| 0 | Withdraw | `stake[32] recipient[32] lamports:u64` | 73 |
| 1 | AuthorizeWithdrawer | `stake[32] new_withdrawer[32]` | 65 |
| 2 | SetLockup | `stake[32] unix_timestamp:Option<i64> epoch:Option<u64> custodian:Option<[32]>` | 36 to 84 |
| 3 | ReplaceKey | `index:u8 raw_pk[897]` | 899 |
| 4 | SetThreshold | `threshold:u8` | 2 |

Decoding is strict: unknown tag, short input, an Option flag other than 0 or 1, or trailing bytes all fail (`InvalidInstructionData` on chain). The on-chain parser reads fields straight from the instruction data and accepts exactly the byte strings `core::Action::encode` produces.

## 8. Errors

`ProgramError::Custom(code)`. Codes are append-only: never renumbered or reused.

| code | name | code | name |
|---|---|---|---|
| 0 | AlreadyFinalized | 8 | BadSignature |
| 1 | NotFinalized | 9 | InsufficientApprovals |
| 2 | BadThreshold | 10 | HashMismatch |
| 3 | KeySlotFilled | 11 | AccountMismatch |
| 4 | KeyIndexOutOfRange | 12 | BadPubkey |
| 5 | MissingKeys | 13 | DuplicateKey |
| 6 | NoPending | 14 | WithdrawerIsBunker |
| 7 | AlreadyApproved | | |

These codes overlap the native stake program's `StakeError` codes (for example `Custom(1)` is our `NotFinalized` and the stake program's `LockupInForce`). A client MUST attribute a custom error to the program that failed (from the transaction logs), not to the code alone. The CLI does this, for preflight failures from the simulation logs and for transactions that landed and failed from the logs of the landed transaction, legacy or v1 (it reads them with `maxSupportedTransactionVersion = 1`).

Built-in errors also used: `InvalidInstructionData` (bad length, unknown tag, malformed action), `NotEnoughAccountKeys`, `InvalidAccountData` (bad layout, extra accounts on tags 5–6), `InvalidArgument` (not writable, wrong sysvar), `IllegalOwner`, `IncorrectAuthority`, `IncorrectProgramId`, `MissingRequiredSignature`, `AccountAlreadyInitialized`, `ArithmeticOverflow`.

## 9. Transaction size

Every instruction except ExecuteWithSigs fits a legacy transaction (1232 bytes), so holders can approve one by one from separate devices and wallets without v1 support. Measured on devnet (`docs/DEMO.md`): AddKey 1,103 B, Propose 943 B, Approve 911 B, Execute Withdraw 578 B, Execute SetLockup 377 B; Execute ReplaceKey 1,143 B (tests). ExecuteWithSigs is a v1 transaction (limit 4096 bytes): 1,886 B with 2 signatures (devnet), about 3,117 B with 3 signatures (tests). A v1 transaction needs an explicit loaded-accounts-data-size limit; the CLI sets 512 KiB.

## 10. Invariants

Each invariant names the tests that pin it as `file::function`: `setup`, `vote`, `execute_keys`, `execute_stake`, `execute_oneshot` and `premise` are files in `program/tests/`; `core` is `core/tests/core.rs`; module paths such as `falcon_keys::tests` are unit tests inside `cli/src/` or `program/src/` as noted. "Structural" means it follows from where the code can reach a call, checked by reading the code; tests show it from the outside.

**I1. Quorum, Execute.** Execute succeeds only if a proposal is pending, at least `threshold` distinct present slots have their bit set in `approvals`, and `sha256(action_bytes) == pending_hash`.
- `execute_keys::execute_below_threshold_fails`, `execute_keys::single_approval_is_not_quorum_at_threshold_2`, `execute_keys::set_threshold_3_requires_all_three`, `execute_keys::execute_without_pending_fails`, `execute_keys::execute_with_different_bytes_fails`, `execute_stake::attacker_execute_without_approvals_fails`

**I2. Quorum, ExecuteWithSigs.** ExecuteWithSigs succeeds only if it carries at least `threshold` and at most `key_count` entries, each naming a distinct present slot, each with a valid signature by that slot's key over `msg(program_id, bunker, nonce, sha256(action_bytes))` at the current nonce.
- `execute_oneshot::oneshot_below_threshold_rejected`, `execute_oneshot::oneshot_more_sigs_than_keys_rejected`, `execute_oneshot::oneshot_duplicate_key_index_rejected`, `execute_oneshot::oneshot_key_index_out_of_range_rejected`, `execute_oneshot::oneshot_truncated_data_rejected`, `execute_oneshot::oneshot_attacker_garbage_sigs_rejected`, `execute_oneshot::oneshot_sigs_bind_to_the_action`

**I3. Distinct holders.** One slot counts at most once toward a quorum (a second Approve, a second same-hash Propose, or the proposer approving, fails with `AlreadyApproved`), and no two present slots hold the same key (`DuplicateKey`, at AddKey and at ReplaceKey). So `threshold` approvals means `threshold` different registered keys.
- `vote::approve_same_key_twice_fails`, `vote::same_hash_propose_by_a_second_key_adds_an_approval`, `execute_oneshot::oneshot_duplicate_key_index_rejected`, `setup::add_key_slot_rules`, `execute_keys::replace_key_validation`

**I4. Signature binding.** A signature counts only if it verifies, by the key stored in the slot it names, over the 119-byte message of section 4 for this program id, this bunker address, the nonce required by section 5 and the exact action hash.
- `vote::signature_bound_to_action_hash_and_bunker`, `vote::approve_with_wrong_key_index_sig_fails`, `vote::signature_over_old_nonce_rejected`, `execute_oneshot::oneshot_sigs_bind_to_the_action`, `core::message_layout` (in `core/tests/core.rs`)

**I5. Execution nonce.** Section 5 holds: only a successful Execute or ExecuteWithSigs changes `nonce`, each by exactly +1; Propose and Approve never change it; a failed instruction changes nothing. Hence `nonce` never decreases, and while a proposal is pending `proposal_nonce == nonce`.
- `vote::propose_and_approve_do_not_move_the_nonce`, `vote::approve_leaves_nonces_alone`, `execute_keys::execute_clears_pending_and_old_approvals_unusable`, `execute_stake::withdraw_with_quorum_and_withdrawer_succeeds`, `execute_oneshot::oneshot_withdraw_with_two_sigs_in_v1_tx`, `execute_oneshot::oneshot_invalidates_pending_proposal`, `execute_oneshot::hostile_propose_does_not_stop_an_in_flight_oneshot`
- UNTESTED: the `ArithmeticOverflow` branch at `nonce = u64::MAX` (unreachable in practice: 2^64 executions).

**I6. No replay across executions.** Signatures are role-less approvals of `(nonce, action_hash)`: one key's signature may serve as its Approve, its same-hash Propose or an ExecuteWithSigs entry, and counts at most once toward a quorum (I3). Once an execution moves the nonce, every signature made at the old nonce is rejected on every path (Propose, Approve, ExecuteWithSigs). So an action never executes twice from the same signatures, and a signature never contributes to two executions.
- `execute_keys::replay_executed_action_fails` (Propose, Approve and ExecuteWithSigs replays after an execution), `execute_oneshot::oneshot_sigs_are_single_use`, `vote::replayed_propose_sig_rejected`, `vote::signatures_are_role_less_approvals`, `vote::approve_without_pending_fails`, `vote::replaced_proposal_can_be_revived_at_the_same_nonce` (the last part)

**I7. Proposal replacement and joining.** A successful Propose for the pending hash adds exactly the proposer's bit; a Propose for any other hash replaces the pending proposal and sets `approvals` to exactly the proposer's bit. Approvals given to a replaced proposal never count toward another hash. Within the same nonce, a replaced proposal can be revived by re-landing its signatures (they are still valid); cancelling needs a quorum execution.
- `vote::propose_sets_pending_and_first_approval`, `vote::approve_second_key_sets_bit`, `vote::same_hash_propose_by_a_second_key_adds_an_approval`, `vote::replaced_proposal_resets_approvals`, `vote::replaced_proposal_can_be_revived_at_the_same_nonce`

**I8. Completion and liveness of the one-shot.** After a successful Execute or ExecuteWithSigs, `pending = 0` and `approvals = 0`, and a proposal pending before it can no longer be approved or executed. No Propose or Approve by any party (a single key holder, or a keyless party re-landing seen signatures) can make a valid ExecuteWithSigs at the current nonce fail: it only changes the pending proposal.
- `execute_keys::execute_clears_pending_and_old_approvals_unusable`, `execute_oneshot::oneshot_invalidates_pending_proposal`, `execute_stake::withdraw_with_quorum_and_withdrawer_succeeds`, `execute_oneshot::hostile_propose_does_not_stop_an_in_flight_oneshot`, `execute_oneshot::keyless_relander_can_flip_pending_but_not_stop_the_oneshot`

**I9. Atomicity.** A failing Execute or ExecuteWithSigs leaves the bunker unchanged (pending, approvals, nonce, keys, threshold), including when the failure is inside the stake-program CPI; the same approved proposal can be executed later.
- `execute_stake::withdraw_active_stake_reverts_and_keeps_pending`, `execute_keys::replace_key_validation`, `execute_oneshot::oneshot_keeps_stake_account_checks`, `execute_oneshot::authorize_withdrawer_to_the_bunker_itself_is_rejected`

**I10. Custodian signature.** The bunker PDA signs a stake-program instruction only inside Execute or ExecuteWithSigs, after I1 or I2 hold, and only the one stake instruction (Withdraw, Authorize(Withdrawer) or SetLockup) encoded in the approved action bytes, with every argument taken from those bytes. Its only other signature is in InitBunker, for the system-program CreateAccount / Allocate / Assign of its own still-uninitialized address.
- Structural: `invoke_signed` appears only in `processor/setup.rs::init_bunker` (system program) and `processor/execute.rs::Custody::invoke` (program id fixed to `STAKE_PROGRAM_ID`), reached only from `execute` / `execute_with_sigs` after their checks.
- `execute_stake::attacker_execute_without_approvals_fails`, `execute_stake::attacker_own_bunker_is_not_the_custodian`, `execute_stake::migrate_custodian_to_other_pubkey`, `execute_oneshot::oneshot_attacker_garbage_sigs_rejected`, `core::stake_bytes_match_reference` (the CPI data equals the stake program's own encoding)

**I11. Account binding.** For stake actions, the accounts passed are exactly the ones named in the action (stake, recipient), writable where required, the real clock and stake_history sysvars, the real stake program, and a signing withdrawer.
- `execute_stake::account_mismatch_rejected`, `execute_stake::sysvars_program_signer_and_writable_checked`, `execute_oneshot::oneshot_keeps_stake_account_checks`

**I12. Bunker identity.** After InitBunker, every instruction acts only on a program-owned account of length 3192 with discriminator 1 whose address is the PDA of its stored `(initializer, bunker_id, bump)`; a copy of valid bunker bytes at any other address is refused. InitBunker creates only the PDA of `(signing initializer, bunker_id)` and never re-initializes an existing bunker; a pre-funded address does not block it.
- `setup::setup_rejects_foreign_or_forged_bunker_account`, `vote::forged_copy_of_a_bunker_is_rejected`, `vote::rejects_wrong_owner_and_readonly`, `setup::init_cannot_be_rerun_and_rejects_wrong_accounts`, `setup::front_run_with_same_id_gets_different_address`, `setup::init_survives_prefunded_pda`

**I13. Strict account counts.** Execute and ExecuteWithSigs take exactly the accounts listed for the action: fewer fails with `NotEnoughAccountKeys`, more with `InvalidAccountData` (ReplaceKey and SetThreshold take the bunker only).
- `execute_stake::account_count_is_strict`, `execute_oneshot::oneshot_keeps_stake_account_checks`

**I14. Strict decoding.** Execute and ExecuteWithSigs accept exactly the action byte strings `core::Action::encode` produces; anything else (unknown tag, wrong length, Option flag not 0/1, trailing bytes) fails with `InvalidInstructionData`, even when its hash was approved. An unknown instruction tag (not 0–6) fails with `InvalidInstructionData`.
- `setup::unknown_tag_rejected`, `execute_oneshot::hand_parser_accepts_exactly_what_core_encodes`, `execute_oneshot::hand_parser_rejects_malformed_actions`, `execute_keys::execute_garbage_bytes_with_matching_hash_is_invalid_data`, `core::roundtrip_every_variant`, `core::decode_rejects_trailing_and_short`, `core::set_lockup_fixed_byte_layout`, `core::authorize_withdrawer_field_order`

**I15. Threshold bounds.** Every bunker satisfies `1 ≤ threshold ≤ key_count ≤ 3`, at InitBunker, at Finalize and after every SetThreshold.
- `setup::rejects_threshold_0_and_gt_key_count`, `execute_keys::set_threshold_bounds`

**I16. Setup authority and freeze.** Before Finalize, only the stored initializer can AddKey or Finalize. Finalize requires every one of the `key_count` slots to be filled. After Finalize, AddKey and Finalize fail with `AlreadyFinalized`, so keys and threshold change only through quorum-approved ReplaceKey and SetThreshold.
- `setup::non_initializer_cannot_add_key_or_finalize`, `setup::finalize_rejects_missing_key`, `setup::add_key_after_finalize_fails`, `execute_keys::replace_key_then_old_key_rejected`, `execute_keys::set_threshold_3_requires_all_three`

**I17. Finalized gate and slot range.** Propose, Approve, Execute and ExecuteWithSigs fail with `NotFinalized` on an un-finalized bunker, and every `key_index` must name a present slot below `key_count`.
- `vote::propose_requires_finalized_and_valid_index`, `execute_oneshot::oneshot_on_unfinalized_bunker_rejected`, `execute_oneshot::oneshot_key_index_out_of_range_rejected`

**I18. Key validity.** Every present slot holds the prepared form of a raw key with header `0x09` that the verifier crate accepts. A rejected key (AddKey or ReplaceKey) never persists, and a replaced key can no longer sign.
- `setup::bad_pubkey_header_rejected`, `setup::init_add_finalize_happy_path`, `execute_keys::replace_key_validation`, `execute_keys::replace_key_then_old_key_rejected`

**I19. Not to itself.** AuthorizeWithdrawer whose `new_withdrawer` is the bunker's own address fails with `WithdrawerIsBunker` (on both execution paths). Reason: the stake program accepts the custodian's signature as the withdrawer's when they are the same key, so a bunker that is also the withdraw authority lets the quorum alone control the stake (see I20). Only the bunker's own address is rejected: a different bunker B as new withdrawer is accepted on chain (the CLI refuses any off-curve new withdrawer unless `--force`); see the I20 qualification.
- `execute_oneshot::authorize_withdrawer_to_the_bunker_itself_is_rejected`, `execute_stake::both_factors_can_hand_the_stake_to_another_bunker`

**I20. Two factors for moving funds.** For a stake whose withdraw authority is not the bunker itself: Withdraw and AuthorizeWithdrawer succeed only with the quorum (I1/I2) AND the signature of the stake's current withdraw key. SetLockup needs only the quorum (the stake program's rule); after an unlock the withdraw key alone controls the stake again. Qualification: whenever the stake's withdraw authority and its custodian are the same bunker PDA, that bunker's quorum alone controls the stake and the two-factor property is lost. The owner can bring this about in three ways, each needing at least what the owner already has: (1) outside this program, at account creation; (2) outside this program, with the withdraw key alone while the lockup is not in force (after a quorum-approved unlock); (3) through this program with both factors: AuthorizeWithdrawer with `new_withdrawer` = a different bunker B (quorum + withdraw key; I19 rejects only the bunker's own address), then SetLockup with `custodian = B` (quorum), after which B's quorum alone controls the stake. None of these is open to someone holding only one factor; the program refuses only the direct case (I19), and the CLI requires `--force` for an off-curve new withdrawer.
- `execute_stake::sysvars_program_signer_and_writable_checked`, `execute_stake::authorize_withdrawer_with_quorum_succeeds`, `execute_stake::unlock_via_set_lockup_then_withdrawer_alone_can_withdraw`, `execute_stake::withdrawer_set_to_the_bunker_outside_the_program_loses_the_second_factor` (pins qualification 1), `execute_stake::both_factors_can_hand_the_stake_to_another_bunker` (pins qualification 3)

**I21. Withdraw-key thief.** With the lockup in force and the bunker as custodian, someone holding only the withdraw key (and the staker role) cannot withdraw, change the withdrawer, change the lockup, or move lamports into an account without the same lockup: direct stake instructions, Split, Merge, MoveStake and MoveLamports all fail or keep the funds under the bunker's lockup; the thief's own bunker is not the custodian; garbage or self-made Falcon signatures are rejected. (This is a property of the native stake program's lockup rules together with I10.)
The instruction variants are covered too: `AuthorizeChecked`, `AuthorizeWithSeed` and `AuthorizeCheckedWithSeed` for the withdrawer fail with `CustodianMissing` (the seed variants are tested on a stake whose authority is a seed-derived address of the thief's base key; naming the bunker as an unsigned custodian account fails with `CustodianMissing` for the non-seed variants and `MissingRequiredSignature` for the seed variants), and `SetLockupChecked` fails with `MissingRequiredSignature`.
- `premise::withdrawer_alone_cannot_withdraw_or_reauthorize_under_lockup`, `premise::deactivated_stake_is_still_locked_without_custodian`, `execute_stake::attacker_direct_withdraw_fails`, `execute_stake::attacker_direct_authorize_withdrawer_fails`, `execute_stake::attacker_direct_set_lockup_fails`, `execute_stake::attacker_authorize_checked_withdrawer_fails`, `execute_stake::attacker_authorize_with_seed_withdrawer_fails`, `execute_stake::attacker_authorize_checked_with_seed_withdrawer_fails`, `execute_stake::attacker_set_lockup_checked_fails`, `execute_stake::attacker_split_then_withdraw_fails`, `execute_stake::attacker_merge_cannot_shed_the_lockup`, `execute_stake::attacker_move_lamports_to_unlocked_stake_fails`, `execute_stake::attacker_move_stake_to_unlocked_stake_fails`, `execute_stake::attacker_own_bunker_is_not_the_custodian`, `execute_stake::attacker_propose_with_garbage_signature_fails`, `execute_oneshot::oneshot_attacker_garbage_sigs_rejected`

**I22. Liveness.** Every signature the reference signer produces (any length up to 666 bytes, zero-padded) verifies on chain, and any `threshold`-sized subset of the keys can act (one lost key does not block a 2-of-3 bunker).
- `vote::all_signature_lengths_verify` (200 signatures), `falcon_keys::tests::real_signatures_fit_and_verify` (in `cli/src/falcon_keys.rs`), `falcon_keys::tests::long_signatures_are_resigned_not_panicked_on`, `execute_stake::withdraw_with_keys_0_and_2_succeeds`

**I23. Frozen error codes.** The codes of section 8 are fixed.
- `error::tests::error_codes_are_frozen` (in `program/src/error.rs`), `errors::tests::bunker_table_is_pinned_to_the_program_enum` (in `cli/src/errors.rs`)

**I24. Transaction size.** Every instruction except ExecuteWithSigs fits a 1232-byte legacy transaction; ExecuteWithSigs with up to 3 signatures fits a 4096-byte v1 transaction.
- `setup::add_key_tx_under_1232_bytes`, `vote::approve_tx_size_and_cu`, `execute_keys::execute_replace_key_cu_and_size`, `execute_stake::execute_stake_cu_and_size`, `execute_oneshot::oneshot_withdraw_with_two_sigs_in_v1_tx`, `execute_oneshot::oneshot_replace_key_with_three_sigs_is_the_largest_shape`

**I25. Account layout.** The field offsets of section 3 are fixed.
- compile-time asserts in `program/src/state.rs`; `state::tests::decoder_is_pinned_to_the_program_layout` and `state::tests::expected_address_matches_program_derivation` (in `cli/src/state.rs`)

**I26. No close, realloc or re-init.** No instruction closes a bunker account, reallocates it, transfers its lamports out, changes its owner, or initializes it again. (Closing and recreating a bunker would reset its nonce to 0 and revive every old signature; a re-init would hand the keys back to the initializer.) After InitBunker the account's size, owner and address never change, and `nonce` only grows (I5).
- Structural: the dispatch in `program/src/lib.rs` has exactly the seven instructions of section 6; the only system-program CPIs are in `processor/setup.rs::init_bunker`, on the still-uninitialized PDA (CreateAccount, or for a pre-funded address a top-up Transfer from the payer to the PDA, Allocate and Assign), and no code path writes the bunker's lamports, owner or length; the stake-program CPIs in `processor/execute.rs` take the bunker only as the read-only signing custodian.
- `setup::init_cannot_be_rerun_and_rejects_wrong_accounts`, `setup::unknown_tag_rejected`

## 11. Not specified here

The CLI's client-side checks (trust gate for bunkers, danger checks, confirmations) are defense in depth, not part of the on-chain guarantees; see `docs/THREAT_MODEL.md`. The trust assumptions (Falcon verifier, stake program, upgrade authority) are also listed there.

## Appendix A: lean-bunker

lean-bunker is this program written in Lean 4 and compiled with lean-svm ([LEAN.md](LEAN.md)). Sections 1 to 10 apply to it unchanged, except for what this appendix says. Lean code cannot verify Falcon-512 itself, so lean-bunker calls `falcon-verify` (`verifier/`) over CPI. `falcon-verify` takes no accounts and answers through return data. This appendix is normative for the Lean build and does not change the deployed Rust v1 program.

**A.1 The verifier account.** The `falcon-verify` program account sits right after the bunker for tags 1, 3, 4, 5 and 6:

| tag | name | accounts in the Lean build |
|---|---|---|
| 0 | InitBunker | unchanged: payer (s,w), initializer (s), bunker (w), system program |
| 1 | AddKey | initializer (s), bunker (w), **verifier** |
| 2 | Finalize | unchanged: initializer (s), bunker (w) |
| 3 | Propose | bunker (w), **verifier** |
| 4 | Approve | bunker (w), **verifier** |
| 5 | Execute | bunker (w), **verifier**, then the action's accounts (section 6.3) |
| 6 | ExecuteWithSigs | bunker (w), **verifier**, then the action's accounts |

The verifier account's address MUST be `VERIFIER_ID = 7kU2N9ZLbjvFLBUnMD3PLQqsD65TAH8JUyzkz7utDymX`; otherwise the instruction fails with `IncorrectProgramId`. The same program deployed at another address is refused too. It need not be writable or a signer.
- `lean_only::verifier_must_be_the_pinned_program`

**A.2 Check order.** The verifier check runs right after the first account-count check and before every state check (writable, owner, layout, address, phase, key index, signature). For tags 1, 3 and 4 the account-count and data-length checks come before it. For tags 5 and 6 it comes right after the `n ≥ 2` account-count check (bunker and verifier present) and before the data-length checks; the exact count of the action's accounts is checked later, after the state checks (A.4). The order matters only when the verifier is wrong and something else is wrong too.
- `lean_only::verifier_check_precedes_the_state_checks` (tags 3 to 6); the order for tag 1 (AddKey) is by inspection of `Handlers/Setup.lean`

**A.3 Verifier answers.** Verify (`[1] ‖ prepared_pk[1024] ‖ sig[666] ‖ msg[119]`) must return exactly `[1]` (valid) or `[0]` (invalid), with return-data program id `VERIFIER_ID`. `[0]` gives the bunker's own `BadSignature`; anything else (no return data, another byte, another length, another program id) fails with `InvalidAccountData`. Prepare (`[0] ‖ raw_pk[897]`) must return the 1024-byte prepared key from `VERIFIER_ID`, or no return data for an undecodable key, which gives `BadPubkey`; any other length or program id fails with `InvalidAccountData`. A failing CPI fails the instruction.
- `lean_only::verdict_other_than_one_or_zero_is_refused`, `lean_only::undecodable_key_with_good_header_is_bad_pubkey`, `setup::bad_pubkey_header_rejected`, `vote::*` (under `BUNKER_VARIANT=lean`)

**A.4 I13 in the Lean build.** The account counts of tags 1 and 3 to 6 are one more than in section 6: AddKey needs 3 accounts, Propose and Approve 2. Execute and ExecuteWithSigs count the action's accounts after `bunker, verifier`, so they take exactly 8 (Withdraw), 6 (AuthorizeWithdrawer), 4 (SetLockup) or 2 (ReplaceKey, SetThreshold) accounts. Fewer fails with `NotEnoughAccountKeys`, more with `InvalidAccountData`, as in I13. Tags 0 to 4 still ignore extra accounts.
- `execute_stake::account_count_is_strict`, `execute_oneshot::oneshot_keeps_stake_account_checks` (under `BUNKER_VARIANT=lean`), `lean_only::execute_accounts_are_counted_after_the_verifier`, `lean_only::accounts_beyond_the_parser_capacity_are_ignored`

**A.5 Transaction size.** The verifier account adds 33 bytes to every transaction that carries one of tags 1 or 3 to 6 (a 32-byte key and a 1-byte account index). AddKey with a separate fee payer is then exactly 1,232 bytes, the legacy limit, with no room left. With payer = initializer, as the CLI sends it, it is 1,136 bytes (the 1,103 bytes of section 9 plus 33; computed, not measured on devnet). I24 still holds. The other sizes are in [LEAN.md](LEAN.md#7-measurements).
- `lean_only::add_key_with_verifier_fits_a_legacy_transaction`, plus the I24 tests under `BUNKER_VARIANT=lean`

**A.6 Error encoding.** The Lean entrypoint returns errors in Rust's `ProgramError` encoding: `Custom(n)` for `n ≠ 0` is `n`, `Custom(0)` (`AlreadyFinalized`) is `0x1_0000_0000`, and the built-in errors use their usual values. The codes of section 8 are unchanged.
- `lean_only::custom_zero_is_reported_as_an_error`

**A.7 Trust.** The Lean build adds `falcon-verify` and its upgrade authority to the trusted components ([THREAT_MODEL.md](THREAT_MODEL.md#trusted-components)). What is proved about the Lean build, and what is not, is in [LEAN.md](LEAN.md).
