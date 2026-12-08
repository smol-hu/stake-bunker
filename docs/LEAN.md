# lean-bunker: the Lean 4 build

> **Unaudited. Devnet demo only. Do not use with real funds.**

lean-bunker is the stake-bunker program of [SPEC.md](SPEC.md) written in Lean 4 (`lean/LeanBunker/`) and compiled to an sBPF v3 `.so` by [lean-svm](https://github.com/aeyakovenko/lean-svm) (rev `d27a8bf`). Lean code cannot verify Falcon-512 itself, so it calls a small Rust program, `falcon-verify` (`verifier/`), over CPI. `falcon-verify` wraps the `solana-falcon512` crate and returns its verdict as return data. Behaviour, instruction data, the 3192-byte account layout, PDA seeds, the approval message and the error codes are those of SPEC v1. The only on-chain difference is one extra account, the pinned `falcon-verify` program ([SPEC Appendix A](SPEC.md#appendix-a-lean-bunker)).

Status: built and tested in LiteSVM, and deployed on devnet next to the Rust v1 program: lean-bunker `DpYnhiu1auwMJtEYmefkSKDVw82aFmGSMArnG7XzEp55` (the `--certify` build) and `falcon-verify` `7kU2N9ZLbjvFLBUnMD3PLQqsD65TAH8JUyzkz7utDymX`, both **upgradeable** with upgrade authority `3gC3o8VGdeD7c6esCbWV6vVurgZBbKCZ4fx9A56gwDxJ`. On 2026-12-08 lean-bunker was upgraded in place to the current `--certify` build (lean-svm `d27a8bf`, sha `a80ccdca…`, 21,976 B); the previous build there was `669093d6…` (lean-svm `2cf9ab1`, 21,824 B). Both devnet programs match [§6](#6-build-and-reproduce) (`a80ccdca…`, `a3df6208…`). Check with `solana program dump <id> out.so -u devnet` and `sha256sum out.so`. The proofs of [§2](#2-what-is-proved) are about this source (lean-svm `d27a8bf`, `writePdaSignerSeeds4`), the one deployed. A full devnet demo run against the upgraded deployment, attacker attempts included, is [demo-log-lean.txt](demo-log-lean.txt) (run it with `VARIANT=lean LEAN_PROGRAM_ID=DpYnhiu1auwMJtEYmefkSKDVw82aFmGSMArnG7XzEp55 scripts/devnet-demo.sh`).

Contents: [what runs where](#1-what-runs-where), [what is proved](#2-what-is-proved), [what is not proved](#3-what-is-not-proved), [assumptions](#4-assumptions), [trust base](#5-trust-base), [build and reproduce](#6-build-and-reproduce), [measurements](#7-measurements), [lean-svm limits we met](#8-lean-svm-limits-we-met).

## 1. What runs where

| part | where | what it does |
|---|---|---|
| handlers | `lean/LeanBunker/Handlers/{Setup,Vote,Execute}.lean`, `StakeCpi.lean`, `Verifier.lean` | the seven instructions of SPEC §6, in `SolanaM` (lean-svm's Solana monad) |
| entrypoint | `lean/LeanBunker/Entrypoint.lean` | account parsing (duplicates resolved to the original account) and error encoding |
| verifier | `verifier/src/lib.rs` (`falcon-verify`, Rust) | tag 0 Prepare: raw key → 1024-byte prepared key, or no return data for a bad key. Tag 1 Verify: `[1]` valid, `[0]` invalid. Reads no accounts. |
| model | `lean/LeanBunker/Model/` | a pure state machine of the approval rules (layer ①) |
| handler proofs | `lean/LeanBunker/Proofs/` | theorems about the handler code itself (layer ②) |
| tests | `program/tests/` | the same LiteSVM suite runs against either `.so` (`BUNKER_VARIANT=lean` picks this one), plus `lean_only.rs` |

## 2. What is proved

Two layers. Every theorem is checked by the Lean kernel with no `sorry`, no `native_decide` and no `bv_decide`. It depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. `scripts/check-axioms.sh` checks this for every declaration of the library, and checks that the headline theorems are exactly the 49 below.

### Layer ①: the model (`LeanBunker.Model`)

`Model.step` is a pure transition function over an abstract bunker state. It mirrors the checks of the Lean handlers in their order. Keys, hashes, signatures, action bytes and addresses are abstract types. Falcon verification, key preparation, sha256, action decoding and the stake CPI are an `Oracle`, and every theorem holds for every oracle. The model leaves out the checks that depend only on the transaction (verifier id, writable, owner, layout, PDA address, account count, data length). A model state stands for a well-formed bunker, and a model instruction for one that passed those checks. The list of what is abstracted is in the module doc of `Model/State.lean`.

**These theorems are about the model, not about the deployed bytes.** Nothing proves that the handlers compute `Model.step` (item 4 below was not attempted).

| theorem (`LeanBunker.Model.`) | SPEC | statement in words |
|---|---|---|
| `I1_execute_needs_quorum` | I1 | Execute succeeds only on a finalized bunker with a pending proposal whose hash is `sha256(action)`, and at least `threshold` distinct slots, each present, below `key_count` and approved. |
| `I2_oneshot_needs_threshold_valid_distinct` | I2 | ExecuteWithSigs succeeds only on a finalized bunker, with `threshold` to `key_count` entries naming distinct present slots below `key_count`, each with a signature the oracle accepts for that slot's key over `(nonce, sha256(action))` at the current nonce. |
| `I3_slot_counts_once` | I3 | With a proposal pending, an approved slot gets `AlreadyApproved` from a second Approve and from a second same-hash Propose, whatever the signature. An ExecuteWithSigs naming a slot twice never succeeds. |
| `I3_present_keys_distinct`, `I3_init_keys_distinct` | I3 | No two present slots hold the same key: true of a new bunker, and kept by every successful instruction. |
| `I5_nonce_only_on_execution` | I5 | A successful Execute or ExecuteWithSigs moves the nonce by exactly +1. Every other successful instruction leaves it unchanged. |
| `I5_failure_changes_nothing` | I5 | A failed instruction changes nothing (by construction of the model, as on chain by atomicity). |
| `I5_nonce_bound` | I5 | The nonce never passes `u64::MAX`. |
| `I5_proposal_nonce` | I5 | Only Propose writes `proposal_nonce`, and it writes the current nonce. "Pending implies `proposal_nonce == nonce`" is kept. |
| `I6_no_signature_across_executions` | I6 | Let an execution succeed at nonce N, then anything run. Take a signature σ that the oracle accepts for key k and hash h only at N. Then no Propose of h, no Approve of a pending h, and no ExecuteWithSigs for an action hashing to h succeeds with σ for a slot holding k. "Accepted only at N" is the hypothesis `honly` ([assumption](#4-assumptions) `falcon_signature_bound_to_nonce`). |
| `I7_propose_join_or_replace` | I7 | A Propose of the pending hash adds exactly the proposer's bit. Any other hash replaces the proposal with exactly the proposer's bit. Nothing else changes. |
| `I8_execution_completes` | I8 | After a successful execution nothing is pending and no approval bit is set. Approve and Execute then fail with `NoPending`. |
| `I8_oneshot_survives_interleaving` | I8 | An ExecuteWithSigs that succeeds still succeeds after any sequence of non-execution instructions, with the same result apart from `pending_hash` and `proposal_nonce`. The external context (stake accounts, chain state) is held fixed. |
| `I15_init_bounds`, `I15_finalize_checks_bounds`, `I15_threshold_bounds_preserved` | I15 | `1 ≤ threshold ≤ key_count ≤ 3` at InitBunker, at Finalize, and after every successful instruction. |
| `I16_setup_gate` | I16 | AddKey and Finalize succeed only when the stored initializer signs, before Finalize. Finalize also needs every slot below `key_count` present. |
| `I16_frozen_after_finalize` | I16 | After Finalize, AddKey and Finalize never succeed. The initializer gets `AlreadyFinalized`. |
| `I16_only_executions_change_keys` | I16 | On a finalized bunker every successful instruction keeps the phase, initializer, key count and present slots. A non-execution also keeps the keys and threshold. |
| `I16_key_changes_by_action` | I16 | A successful execution changes keys or threshold only as its decoded action says: a stake action changes neither, ReplaceKey changes exactly its slot to a key distinct from the other present keys, SetThreshold sets a threshold in `1..key_count`. |
| `I17_finalized_gate` | I17 | On an un-finalized bunker Propose, Approve, Execute and ExecuteWithSigs fail with `NotFinalized`. |
| `I17_key_index_in_range` | I17 | A successful Propose or Approve names a present slot below `key_count`. |
| `trace_nonce_eq_executions`, `trace_nonce_monotone` | I5 | Over any sequence of transactions the nonce grows by exactly the number of successful executions, and never decreases. |
| `trace_invariants` | I3, I5, I15 | Every reachable bunker satisfies the bounds, distinct keys, `proposal_nonce == nonce` while pending, and `nonce ≤ u64::MAX`. |

Two limits on reading these:

- **I6 and the Execute path.** `I6_no_signature_across_executions` is about uses of a signature: a Propose, an Approve, or an ExecuteWithSigs entry. Execute consumes approval bits, not signatures. "No signature counts toward two Executes" follows from I8 (an execution clears every bit) and I6 (the old signature cannot set a bit again), but that step is an informal argument, not a theorem.
- **I8 fixes the external context.** `I8_oneshot_survives_interleaving` holds the stake chain state fixed. It says nothing about an interleaving that also changes the stake account, under which the stake CPI itself may fail.

Non-vacuity: `Model/Witness.lean` runs the model with a concrete oracle in the kernel. Setup, Propose, Approve, Execute and ExecuteWithSigs all succeed on a reachable state. Forged signatures, replays, a frozen setup and a missing quorum are rejected with the SPEC's errors, and I6's hypothesis is satisfiable. Gaps: the witness never runs ReplaceKey, and in the one-shot run the re-landed approval is only checked to fail, not checked to fail with `AlreadyApproved`.

### Layer ②: the handler code (`LeanBunker.Proofs`)

These theorems are about the `SolanaM` handler functions that lean-svm compiles, in lean-svm's model of memory, syscalls and CPI. lean-svm models the callee of every CPI as arbitrary functions of the memory and the invocation: the state's `cpiHandler` gives the return code and memory writes, and, since lean-svm `d27a8bf`, the state's `cpiReturnDataHandler` gives the return data the CPI leaves. A "reaches no CPI" theorem says the outcome is the same under every such handler. The list below has four items: 1 is proved, 2 is partly proved, 3 is proved under an assumption, and 4 was not attempted.

**Item 1: the verifier CPIs are pinned. Proved at function level; for runs where `approve` or `propose` succeeds, also from `checkVerifier` to the call site.**

| theorem (`LeanBunker.Proofs.`) | statement in words |
|---|---|
| `checkVerifier_ok` | `checkVerifier` (run by every handler that takes the verifier account, before any CPI; by inspection, not proved) passes only if the account's key is `VERIFIER_ID`, and changes nothing. |
| `cpiVerify_pinned`, `cpiPrepare_pinned` | If the verifier account's key is `VERIFIER_ID` when `cpiVerify` / `cpiPrepare` is called, every CPI whose return code or writes can affect the outcome is an invocation of `VERIFIER_ID` (return data: rows below) with no account metas, no account infos and no signer seeds. Hypotheses: the key lies at or above the stack pointer, without wrapping, and there are 1896 / 976 bytes of stack. |
| `verify_cpi_targets_pinned_verifier` | The two together. **Function-level only:** `checkVerifier_ok` gives the key at the point where `checkVerifier` runs. The frame from there to the call site is the claim that the key bytes are still `VERIFIER_ID` when the handler reaches `cpiVerify` / `cpiPrepare`. For runs where `approve` or `propose` succeeds, it is proved in effect: their verifier CPI is `ToVerifier` with no verifier-key hypothesis (`approve_ok_only_if_verifier_answered_one`, `propose_ok_only_if_verifier_answered_one`). Not for failing runs, and not for `addKey` and `executeWithSigs`. |
| `cpiVerify_true_only_after_checks` | If `cpiVerify` returns `true`, the return data it read had length 1 (compared as a u64), its byte was 1, and its program id was `VERIFIER_ID`. Stated about the final state, whose return data is the data the CPI left (no later step touches it). It is a property of the bunker's checks; the next rows say where that data came from. |
| `cpiVerify_reaches_verifier_cpi`, `cpiPrepare_reaches_verifier_cpi` | Non-vacuity: a concrete state where two handlers that differ only on invocations of `VERIFIER_ID` give different outcomes. So the CPI is really reached and really targets `VERIFIER_ID`. |
| `cpiVerify_factors_at_cpi`, `cpiPrepare_factors_at_cpi` | `cpiVerify` (`cpiPrepare`) is a prefix up to its CPI followed by a suffix that starts with that CPI (by the monad laws). The rows below use this to name "the invocation it makes": the one decoded from the state the prefix leaves. |
| `cpiVerify_true_only_if_verifier_answered_one`, `cpiVerify_true_verifier_answer` | On the real `cpiVerify`: factored at its CPI, the invocation it makes targets VERIFIER_ID. It returns true only if the runtime's return-data answer for that invocation is `[1]` from a program id padding to VERIFIER_ID. The exact `[1]` needs `callee_return_data_within_max`; without it, the first byte is 1 and the length is 1 as a u64. Under the inputs-above premise, which stays a premise of this generic theorem (discharged for `verifySlot` by the rows below), the request bytes are exactly tag 1 ‖ the 1024/666/msgLen bytes at `pk`/`sig`/`msg`. The request's data length, `1691 + msgLen`, is proved without that premise. Same hypotheses as `cpiVerify_pinned`. "The answer" is the state's `cpiReturnDataHandler`, an arbitrary function: this says which answer the bunker accepts and to which request, not what code runs at `VERIFIER_ID`. |
| `cpiPrepare_true_verifier_answer` | Same for cpiPrepare: tag 0 ‖ the 897 bytes at `rawPk`, answer 1024 bytes. (The theorem proves the answer's length is 1024 as a u64, with no new assumption; it is exactly 1024 bytes under `callee_return_data_within_max`. The request's data length, 898, needs no premise. The bytes `cpiPrepare` then copies out are not stated.) |
| `cpiVerify_verdict_follows_verifier_answer`, `cpiPrepare_result_follows_verifier_answer`, `cpiVerify_rejects_wrong_return_program_id`, `cpiVerify_verdict_follows_request_bytes`, `cpiVerify_inputs_above_witness` | Non-vacuity, evaluated by the kernel: a state meeting every hypothesis above where `cpiVerify` returns `true` for the answer `[1]` and `false` for `[0]` (and `cpiPrepare` `true` for 1024 bytes, `false` for none); `[1]` from the wrong program id is an `InvalidAccountData` error; a handler that answers by the request's first key byte makes the verdict follow the key input, also from a state that meets the inputs-above premise. |
| `verifySlot_ok_only_if_verifier_answered_one` | On the real `Vote.verifySlot bunker verifier progId index hash sig`, with no inputs-above premise: if it succeeds from `s`, then with `sm` the state after the approval message is written (at `s.stackSp - 120`), `t` the state its `cpiVerify` CPI is made from (`cpiVerifyPre`'s; both prefixes are deterministic) and `inv` the invocation that CPI decodes from `t`: `inv` is `ToVerifier`, with data length `1691 + 119`; its data bytes are exactly the Verify tag 1, the 1024 bytes of key slot `index` of the bunker's data, the 666 bytes at `sig`, and `approvalMessageBytes` of the 32 bytes at `progId`, the bunker's 32 key bytes, the bunker's nonce (the u64 at data offset 72) and the 32 bytes at `hash`, all read in `s`; and the return-data handler (`s`'s) answered `inv` with exactly `some (pid, [1])`, `pad32 pid` being `VERIFIER_ID`'s 32 bytes. `approvalMessageBytes` is the 15 bytes `stake-bunker v1` ‖ program id ‖ bunker key ‖ nonce (u64 LE) ‖ hash, 119 bytes; one 119-byte vector is checked against the Rust `approval_message` (`approvalMessageBytes_witness`, Rust test `message_witness_vector`). Hypotheses: the bunker's key and 3192 data bytes, the 32 bytes at `progId` and `hash` and the 666 at `sig` lie at or above the stack pointer without wrapping (`hash` may lie inside the bunker's data); `index < 3`; the verifier account's key is `VERIFIER_ID`, at or above the stack pointer; 2016 bytes of stack (120 + 1896); `callee_return_data_within_max`. It says which answer `verifySlot` accepts and to which request, not what code runs at `VERIFIER_ID` nor that `[1]` means a valid Falcon signature. |
| `verifySlot_ok_witness` | Non-vacuity, evaluated by the kernel: a concrete state meeting every hypothesis of the row above (bunker at `0x400001000`, slot 0) from which `verifySlot` succeeds when the handler answers `[1]`, and fails with `BadSignature` when it answers `[0]`. |
| `approve_ok_only_if_verifier_answered_one`, `propose_ok_only_if_verifier_answered_one` | On the real `Vote.approve` (`Vote.propose`): if it succeeds from `s`, then for `sv`, the state `checkVoting` leaves when run from `s` (the state `verifySlot` is called from; everything in between is pure), `verifySlot` succeeds from `sv` and `VerifierAnsweredOne` holds: the conclusion of the `verifySlot` row, for the request named from the handler's inputs in `s`. That is bunker `s.readU64 views`, verifier `s.readU64 (views + 8)`, slot index `s.readU8 (ixPtr + 1)` (`ixPtr + 33` for propose), the pending hash at data offset `OFF_PENDING_HASH` (the 32 instruction bytes at `ixPtr + 1` for propose) and the signature at `ixPtr + 2` (`ixPtr + 34`), every byte read in `s`. The statement gives `checkVoting` from `s` ending in `sv`, and `verifySlot` succeeding from `sv`. That the handler calls `verifySlot` from this `sv` is the path the proof follows through the code; it is not a separate conjunct. Read with that path, and since `checkVoting`, the message write and `cpiVerifyPre` are deterministic, `sv` and the CPI state are those of the actual run: the CPI went to `VERIFIER_ID` with data `1 ‖ s's key slot ‖ s's 666 signature bytes ‖ the approval message over s's program id, bunker key, nonce and hash`, and the handler answered exactly `[1]`. The nonce is stated as `s.readU64` at data offset 72. The real read happens in `sv`, and it equals that value under the layout hypotheses (`sv` changes nothing at or above `s`'s stack pointer, part of `VerifierAnsweredOne`). `index < 3` and the verifier key being `VERIFIER_ID` are not hypotheses: `checkKeyIndex` and `checkVerifier` check them before the call. Hypotheses: the bunker's key and data, the verifier's key, the 668 (700) instruction-data bytes at `ixPtr` and the 32 bytes at `progId` lie at or above the stack pointer without wrapping; 2136 bytes of stack (120 + 120 + 1896); `callee_return_data_within_max`. No reachability witness for these two (it would need a bunker account passing `checkBunker` and the PDA check). |

**ExecuteWithSigs: no loop-level statement.** ExecuteWithSigs sends each signature entry through `verifySlot` (in its `verifyEntries` loop), and `verifySlot_ok_only_if_verifier_answered_one` applies to each such call whose state meets its hypotheses (for ExecuteWithSigs these, including the verifier-key frame, are not proved). No statement about the whole loop is proved: every entry's request and answer, in terms of the state `executeWithSigs` starts in. In lean-svm's model each earlier verifier CPI's callee may propose memory changes (the state's `cpiHandler`), so such a statement would need an assumption about the callee.

**Item 2: the custodian signature (SPEC I10). Partly proved.**

| theorem (`LeanBunker.Proofs.`) | statement in words |
|---|---|
| `execute_no_cpi_unless_authorized` | Execute reaches no CPI at all (so no stake CPI and no bunker PDA signature) unless all three hold: a proposal is pending, the approval count reaches `threshold`, and `sha256(action)` equals the pending hash. Hypotheses: the views array, the bunker's 3192 bytes and the action bytes lie at or above the stack pointer without wrapping, and there are 168 bytes of stack. |
| `executeWithSigs_no_cpi_below_threshold` | ExecuteWithSigs reaches no CPI at all (neither a verifier CPI nor the stake CPI) when the instruction carries fewer signature entries than `threshold`. **Entry count only.** |

Not proved for item 2:

- With `count ≥ threshold`, nothing proves that ExecuteWithSigs reaches the stake CPI only after every entry's verifier CPI answered "valid". Signature validity is not covered.
- Nothing proves that the only CPIs ExecuteWithSigs makes before the stake CPI are its verifier CPIs.
- Nothing proves that the stake CPI targets `STAKE_PROGRAM_ID` or signs with exactly the bunker's seeds. The CPI's program id comes from the constant in `StakeCpi.lean`, and the tests check the result, but no theorem says so.

**Item 3: Execute consumes exactly one nonce (SPEC I5). Proved under an assumption.**

| theorem (`LeanBunker.Proofs.`) | statement in words |
|---|---|
| `execute_success_bumps_nonce` | If `execute` succeeds, the bunker's nonce bytes (`u64` at data offset 72) are one more than before. It needs the layout hypotheses (776 bytes of stack) and the **assumption** `hcallee`: the CPI callee proposes no change to the bunker's nonce bytes (`callee_proposes_no_nonce_change`, [§4](#4-assumptions)). |

Nothing enforces `hcallee`, and it is stronger than the Agave rule. Neither Agave nor lean-svm stops a callee from proposing such a change. They only restrict which proposed bytes are committed. The theorem excludes an adversarial callee by assumption. It is not about ExecuteWithSigs.

**No reachability witness for items 2 and 3.** No concrete state is exhibited in which `execute` or `executeWithSigs` succeeds in lean-svm's model. Such a state would need sha256 and the PDA derivation (an Ed25519 curve check) to be evaluated in the kernel, which was not done. `execute_success_bumps_nonce` is therefore vacuously true if `execute` cannot succeed in the model. The LiteSVM tests show that the compiled program does succeed, but they are not a proof.

**Item 4: the code computes the model (refinement). Not attempted.** No theorem relates the handlers' effect on the 3192 account bytes to `Model.step`. So the layer ① theorems are not proved of the code or of the `.so`.

## 3. What is not proved

In one list:

- That the handlers implement the model (item 4). The layer ① theorems are about the model only.
- Signature validity on the ExecuteWithSigs path of the real code (item 2 is entry count only), and the stake CPI's target and seeds.
- About the verifier CPIs (item 1), still not proved:
  - what code runs at VERIFIER_ID (`verifier_program_is_falcon_verify`);
  - the ExecuteWithSigs loop: each entry's `verifySlot` call is covered by `verifySlot_ok_only_if_verifier_answered_one`, but no loop-level statement is proved (earlier verifier CPIs may change memory in the model, so it would need a callee assumption; item 1);
  - that `addKey` passes the instruction's raw key to `cpiPrepare` (the inputs-above premise is not discharged at `Setup.installKey`);
  - the bytes cpiPrepare copies out;
  - the frame from checkVerifier to the call sites in `addKey` and `executeWithSigs` (proved for `approve` and `propose` only on successful runs);
  - that the Lean handlers match the Rust handlers byte for byte beyond the tests (for the approval message, one vector is checked against Rust).
- That `falcon-verify` verifies Falcon-512 correctly, and that the code at `VERIFIER_ID` is `falcon-verify` (assumptions, §4).
- Anything about the compiled `.so` beyond what lean-svm's `--certify` checks (§5).
- That Falcon-512 is secure. Against a quantum attacker the Lean build keeps v1's two factors and limits, and adds one more Ed25519 key to trust: the upgrade key of `falcon-verify`, while it is upgradeable ([THREAT_MODEL.md](THREAT_MODEL.md)).
- The SPEC invariants not named in §2 (I4, I9, I11 to I14, I18 to I26) have tests, not proofs, as in v1.

## 4. Assumptions

`lean/LeanBunker/Proofs/Assumptions.lean` lists every hypothesis the layer ② proofs use that the program does not check. None is a Lean `axiom`, and none is discharged.

| name | kind | statement |
|---|---|---|
| `verifier_program_is_falcon_verify` | deployment | The code at `VERIFIER_ID` is `falcon-verify` at the recorded sha256 and is not upgraded. Nothing on chain enforces this while the verifier is upgradeable. |
| `falcon_signature_bound_to_nonce` | cryptographic (I6's `honly`, as `SigOnlyAt`) | A Falcon signature accepted for (key, nonce, hash) is accepted at no other nonce. The signed message contains the nonce, so anything else would be a forgery. |
| `accounts_above_stack` | runtime layout | Account data (from `0x400000000`) lies above every stack address, and no region the proofs read wraps past 2^64. lean-svm's flat memory has no regions. The inputs-above premise of the request-bytes conjuncts (`VerifyInputsAbove`, `PrepareInputAbove`: the key, signature and message lie at or above the stack pointer) is of this kind. It stays a premise of the generic `cpiVerify` / `cpiPrepare` theorems. For `verifySlot` and its `approve` / `propose` corollaries it is derived from their layout hypotheses; it is not discharged at `addKey` or for the ExecuteWithSigs loop. |
| `stack_has_room` | runtime | The stack pointer is at least the bytes a function allocates (1896 for `cpiVerify`, 976 for `cpiPrepare`, 2016 = 120 + 1896 for `verifySlot_ok_only_if_verifier_answered_one`, 2136 = 120 + 2016 for its `approve` / `propose` corollaries, 168 for the Custody theorems, 776 for `execute_success_bumps_nonce`). On Agave a stack overflow aborts the transaction. |
| `callee_proposes_no_nonce_change` | callee behaviour, **not enforced** | The CPI callee proposes no change to the bunker's nonce bytes (`hcallee` of `execute_success_bumps_nonce`). |
| `callee_return_data_within_max` | runtime rule | Every return-data answer of the CPI callee model (the state's `cpiReturnDataHandler`) is at most 1024 bytes (`hmax` of `cpiVerify_true_only_if_verifier_answered_one`, as `ReturnDataWithinMax`). Agave's `sol_set_return_data` rejects more than `MAX_RETURN_DATA` = 1024 bytes, and so does lean-svm's `sysSetReturnData`, but lean-svm's `cpiReturnDataHandler` is not capped (§8). The proof uses only that the data is shorter than 2^64 bytes. |

## 5. Trust base

What has to be right for the proofs and tests above to mean anything about the deployed program:

| component | role | status here |
|---|---|---|
| Lean 4 (v4.36.0) | its kernel checks every proof; its compiler runs lean-svm and the `--certify` validators | trusted |
| lean-svm's `SolanaM` semantics (memory, syscalls, CPI) | the proofs of layer ② are stated in it | trusted to match Agave. Known gaps: the callee's return data is not capped at 1024 bytes, flat memory, wrapping stack (covered by the assumptions in §4). |
| lean-svm `Lower.lean` (Lean → IR extraction) | turns the handler code into the compiler's IR | **trusted in both builds**. lean-svm's README lists it as remaining trusted code. `--certify` checks the IR's structure after lowering (`lower cert`), not the lowering itself. |
| lean-svm optimizer, register allocation, code generation | IR → sBPF | default build: trusted. `--certify` build: checked on this build by validators that lean-svm proves sound (`lower cert`, `opt cert`, `refinement`: all CERTIFIED, §6). |
| lean-svm peephole optimizer | shrinks the default build | **default build only**. `--certify` skips it, so the shipped `.so` is the certified pre-peephole ELF. |
| lean-svm ELF writer | writes the `.so` | trusted. The per-binary ELF check lean-svm offers was not run for this program. |
| `falcon-verify` (`verifier/`) and `solana-falcon512` 0.2 | Falcon-512 verification and key preparation | trusted, unaudited. `falcon-verify` has no accept-boundary test for an empty message, and its Prepare CU has no bound. |
| native stake program | lockup rules (SPEC I21) | trusted, as in v1 |
| Agave runtime | CPI, return data, account ownership and writability, `sol_sha256`, PDA derivation, atomicity | trusted, as in v1 |
| upgrade keys | whoever holds the upgrade key of lean-bunker **or** of `falcon-verify` can replace its code | trusted while either is upgradeable ([THREAT_MODEL.md](THREAT_MODEL.md)) |

**Recommended build: `--certify`.** It takes the peephole optimizer out of the trust base and has lean-svm check its own optimizer and code generator on this program. The cost is 680 bytes and 9 to 28 CU per instruction on the paths that do not depend on the signature (§7). The test suite passes on both builds.

## 6. Build and reproduce

Toolchain: Lean `v4.36.0` (`lean/lean-toolchain`, installed by elan), lean-svm rev `d27a8bfacfc44fbea9cdfab2d3d5dbf17523763a` (`lean/lakefile.toml`), plus the Rust and Agave toolchain of the [README](../README.md) Quickstart. Tested on Ubuntu 26.04 under WSL2, x86_64. From the repository root, on Linux:

```
bash scripts/setup-lean.sh                         # once: elan, lean-svm (long first build)
bash scripts/build-lean.sh LeanBunker.Entrypoint LeanBunker.Entrypoint.entrypoint lean_bunker --certify
bash scripts/build-lean.sh LeanBunkerTest.FakeVerifier LeanBunkerTest.FakeVerifier.entrypoint fake_verifier   # test fixture
cargo build-sbf --manifest-path verifier/Cargo.toml         # falcon_verify.so
cargo build-sbf --manifest-path program/Cargo.toml          # the Rust .so (the Rust side of the suite, and the workspace tests)
BUNKER_VARIANT=lean cargo test -p stake-bunker-program      # the LiteSVM suite against the Lean build
cargo test --workspace                                      # the same suite against the Rust build, plus core, CLI, verifier
bash scripts/check-axioms.sh                                # axiom census of the proofs
```

`build-lean.sh` writes `$CARGO_TARGET_DIR/deploy/lean_bunker.so` (default `target/deploy/`, as for cargo) and prints its sha256; the tests look for every `.so` in the same `deploy/` directory. `scripts/w` sets `CARGO_TARGET_DIR` to `~/cargo-target/stake-bunker`. Leave out `--certify` for the default (peephole-optimized) build. On Windows, prefix each command with `scripts/w` from Git Bash.

To build against a `falcon-verify` deployed at another address, change the pinned id in three places: `VERIFIER_ID` in `lean/LeanBunker/Consts.lean`, `LEAN_VERIFIER_ID` in `cli/src/tx.rs` (also used by the tests), and the `VERIFIER_ID` default in `scripts/devnet-demo.sh`. The shas below are for the pinned id `7kU2N9ZLbjvFLBUnMD3PLQqsD65TAH8JUyzkz7utDymX`.

Each Lean build was run twice from a clean `lean/.lake/build`, and `falcon_verify.so` was built again in an empty target directory. Each pair gave the same bytes:

| build | size | sha256 |
|---|---|---|
| `lean_bunker.so`, `--certify` (recommended) | 21,976 B | `a80ccdca724f1db54d8339a6fb2410ef4dd67088ae52b795bd1c3f7186080b17` |
| `lean_bunker.so`, default | 21,296 B | `0a1214ade16a74620c48e36216d4a8ce4c60a9df756f9c7dc5213f450f025766` |
| `falcon_verify.so` (`cargo build-sbf --manifest-path verifier/Cargo.toml`, platform-tools v1.57) | 110,704 B | `a3df62083f7160e776eaba1e336e4d40394c679c813c21dde80af4a47af48e42` |

lean-svm's report for the certified build: 2,705 sBPF instructions, max stack frame 1,920 B, no heap, `lower cert`, `opt cert` and `refinement` CERTIFIED (351 verified pass steps, 0 unverified peephole rewrites). The default build has 2,620 instructions and the same frame.

The lean-bunker on devnet is the `--certify` build above (`a80ccdca…`, upgraded 2026-12-08 from the lean-svm `2cf9ab1` build `669093d690f7b1d6cf746e211b3f72df6d08977b2ce68a33f86c2f7d870ab8a3`, 21,824 B). [demo-log-lean.txt](demo-log-lean.txt) records a run against the upgraded build.

## 7. Measurements

From the LiteSVM tests (`--nocapture` prints of `setup`, `vote`, `execute_keys`, `execute_stake`, `execute_oneshot`), 2026-12-07, with the Lean rows updated on 2026-12-08 for the current source at lean-svm `d27a8bf`. CU is the transaction total, including a ComputeBudget instruction where the test sends one. Falcon verification costs vary with the signature, in steps of about 10k CU, so the rows that verify signatures give the range over several runs. Each run uses fresh random keys. InitBunker varies with the PDA bump search for the random initializer.

| | Rust v1 | Lean, default | Lean, `--certify` |
|---|---|---|---|
| `.so` size | 135,752 B | 21,296 B | 21,976 B |
| InitBunker | 22,498 to 23,998 | 3,166 to 10,666 | 3,175 to 7,675 |
| AddKey (each of 3) | 46,065 to 46,117 | 48,714 to 48,764 | 48,728 to 48,778 |
| Finalize | 359 | 1,726 | 1,740 |
| Propose (1 verify) | 173,847 to 183,958 | 176,827 to 187,125 | 176,757 to 187,262 |
| Approve (1 verify) | 173,299 to 183,635 | 176,749 to 186,912 | 176,748 to 186,984 |
| Execute Withdraw | 9,010 | 10,458 | 10,486 |
| Execute AuthorizeWithdrawer | 12,606 | 14,079 | 14,102 |
| Execute SetLockup (all three fields) | 11,274 | 12,789 | 12,815 |
| Execute ReplaceKey | 46,896 | 49,557 | 49,578 |
| Execute SetThreshold | 700 | 2,127 | 2,143 |
| ExecuteWithSigs Withdraw, 2 signatures | 355,298 to 374,938 | 360,044 to 380,626 | 360,296 to 380,332 |
| ExecuteWithSigs ReplaceKey, 3 signatures | 566,150 to 596,318 | 574,400 to 594,638 | 574,072 to 604,184 |

Runs: 6 (Rust), 7 (each Lean build) for the verify rows; 11 (Rust) and 12 (each Lean build) for the 3-signature row. An earlier series of 20 runs on the default build reached 604,163. The Lean ranges also include 2 runs of each Lean build on 2026-12-08 at lean-svm `d27a8bf`. That bump changed only AddKey and ReplaceKey (+21 to +25 CU: lean-svm's `sol_memcmp` is now fallible, so the duplicate-key check gained an error check that cannot be taken); every other row that does not verify a signature is unchanged.

Transaction sizes (bytes). Every Lean transaction is 33 bytes larger, for the verifier account:

| instruction | Rust v1 | Lean |
|---|---|---|
| AddKey, separate fee payer | 1,199 | 1,232 (the legacy limit exactly) |
| Propose | 943 | 976 |
| Approve | 911 | 944 |
| Execute Withdraw | 578 | 611 |
| Execute AuthorizeWithdrawer | 504 | 537 |
| Execute SetLockup (all three fields) | 393 | 426 |
| Execute ReplaceKey | 1,143 | 1,176 |
| Execute SetThreshold | 245 | 278 |
| ExecuteWithSigs, 2 signatures (v1) | 1,886 | 1,919 |
| ExecuteWithSigs, 3 signatures (v1) | 3,117 | 3,150 |

Notes:

- `falcon-verify` alone: Verify 173,667 CU, Prepare 45,876 CU (`verifier/tests/verify.rs`, whole transaction). Its Prepare cost has no tested bound.
- A Propose or Approve costs about 3 to 4k CU more in the Lean build than in Rust. An Execute costs about 1.4 to 1.5k more (ReplaceKey 2.6k, as it also calls Prepare); most of that is the bunker address check, which the Lean build does with `create_program_address`. InitBunker costs less.
- **The largest shape is ExecuteWithSigs ReplaceKey with 3 signatures.** It used up to about 604k CU in the Lean runs, against 596k for Rust. The CLI gives a 3-signature one-shot 700,000 CU (200,000 per signature plus 100,000), and the test asserts at most 650,000. A client that sets 600,000 CU would sometimes fail on either build.
- The max stack frame of both Lean builds is 1,920 bytes (`cpiVerify`), and they use no heap.

## 8. lean-svm limits we met

Each limit below was fixed upstream in lean-svm `48a594d`, after [lean-svm#30](https://github.com/aeyakovenko/lean-svm/issues/30). This build is at `d27a8bf`, which contains it.

- **No callee return data in the CPI model.** Fixed: a successful CPI now leaves the return data given by the state's `cpiReturnDataHandler`. **We use it:** the proofs use this return-data model (`cpiVerify_true_only_if_verifier_answered_one` and the other verdict-origin theorems, §2 item 1).
- **`UInt8.shiftLeft` is not supported by lowering.** Fixed (UInt8/UInt16 shifts lower). Not used: the bit masks are still computed in `UInt64`.
- **`writePdaSigner3` is private and handles 3 seeds only.** Fixed: lean-svm now has public 1- to 4-seed PDA signer helpers. **We use** `writePdaSignerSeeds4`: `Signer.lean` writes the 6-byte `b"bunker"` seed and passes the four `(pointer, length)` seeds `[b"bunker", initializer, bunker_id, [bump]]` to it. The 4-seed `writePdaSigner4` takes a 4-byte tag, which does not fit `b"bunker"`.
- **`Err.custom 0` is success.** Fixed: `Err.custom 0` now encodes a non-zero error. Not used: the entrypoint keeps Rust's `ProgramError` encoding (Appendix A), so the on-chain errors are unchanged.

Remaining limit:

- **The callee's return data is not capped.** lean-svm's `cpiReturnDataHandler` has no 1024-byte cap, while its `sysSetReturnData` has one (Agave's `MAX_RETURN_DATA`). So a modelled callee can answer more than 1024 bytes, which no Agave program can. The exact `[1]` of `cpiVerify_true_only_if_verifier_answered_one` takes the cap as the assumption `callee_return_data_within_max` (§4). Candidate note for upstream: cap the handler's answer as `sysSetReturnData` does, or state the cap as a policy predicate like `CpiReturnDataFromCallee`.

> **Unaudited. Devnet demo only. Do not use with real funds.**
