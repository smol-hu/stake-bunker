# Threat model

> **Unaudited. Devnet demo only. Do not use with real funds.**

This document says what stake-bunker is meant to stop, what it does not stop, and what it trusts. The precise on-chain rules and the tests behind each one are in [SPEC.md](SPEC.md); invariant numbers (I1, I2, ...) refer to it.

## Setting

A native stake account is configured as:

- withdraw authority: the owner's ordinary Ed25519 key (kept cold),
- staker authority: the owner's key (by default the same key),
- lockup: `unix_timestamp = i64::MAX`, `epoch = u64::MAX`, custodian = a bunker PDA.

The bunker signs as custodian only after `threshold` of its (up to 3) registered Falcon-512 keys approve the exact action (2-of-3 by default). This is toly's bunker mode for Solana stake ([post, 2026-11-30](https://x.com/toly/status/2127448554340041174)): a 2-of-3 PQC multisig controls the stake's lockup custodian. In his words: "Pqc attacker needs to break your normal rock solid cold storage withdrawal key and the pqc key, and you don’t risk the withdrawals on the new pqc cryptography." toly's post has a Squads multisig as the custodian; this repository is a small standalone custodian program implementing the same idea, as an open reference with a frozen spec and tests. It is not a replacement for Squads' product.

The second half of that sentence is why v1 keeps two factors: a break of the new post-quantum scheme (or of its unaudited verifier) alone must not be enough to withdraw. The program therefore refuses to make the bunker the stake's withdraw authority (SPEC I19, I20). It cannot stop the owner, who holds both factors, from giving up the second factor deliberately; the ways to do that are listed below ("If the bunker is also the withdraw authority").

The attacker we care most about can forge Ed25519 signatures (for example with a large quantum computer) or has simply stolen the withdraw key. We assume they cannot forge Falcon-512 signatures for keys they do not hold.

## What it blocks

An attacker holding only the stake account's withdraw key (which, by default, is also the staker key) cannot:

- **withdraw** any lamports: the stake program requires the custodian's signature while the lockup is in force (`LockupInForce`), also after the stake is deactivated (I21);
- **change the withdraw authority**: `Authorize(Withdrawer)` needs the custodian while locked (`CustodianMissing`) (I21);
- **change or remove the lockup, or change the custodian**: `SetLockup` while the lockup is in force accepts only the current custodian's signature (`MissingRequiredSignature`) (I21);
- **escape through account surgery**: `Split` gives the new account the same lockup and custodian; `Merge`, `MoveStake` and `MoveLamports` require equal authorities and equal lockups unless both lockups have expired, so they fail into an unlocked account (`MergeMismatch`) and work only into an account with the very same lockup, where the funds stay locked (I21; tests `attacker_split_then_withdraw_fails`, `attacker_merge_cannot_shed_the_lockup`, `attacker_move_lamports_to_unlocked_stake_fails`, `attacker_move_stake_to_unlocked_stake_fails`);
- **make the bunker sign**: the PDA signs only inside Execute / ExecuteWithSigs after the quorum check, and only the action the quorum approved (I1, I2, I10). Garbage signatures, signatures from the attacker's own Falcon key, replayed signatures and signatures for a different action, nonce, bunker or program are rejected (I4, I6). A bunker the attacker creates is a different address and is not the custodian (I12, `attacker_own_bunker_is_not_the_custodian`).

These were shown on devnet with failed transactions from an attacker holding only the withdraw key; links are in [DEMO.md](DEMO.md).

## What it does not block, and inherent properties

**Staker-role griefing.** `Authorize(Staker)` needs only the withdraw key's signature and has no lockup check. A withdraw-key thief can therefore take the staker role and deactivate the stake, redelegate it (for example to a validator charging 100% commission, so rewards stop), or split it. They cannot move funds out, change the withdrawer, or change the lockup. Mitigation: none on chain; making the bunker the staker would not help, because the withdraw key could take the role back alone. The owner should watch the account and, if the withdraw key is suspected compromised, have the quorum move the withdraw authority to a fresh key (AuthorizeWithdrawer, which also needs the old withdraw key's signature, so the owner must still hold it).

**An Ed25519 fee payer is still required.** Every Solana transaction, including Propose, Approve and Execute, needs an Ed25519 fee-payer signature. A compromised fee payer can be used for denial of service (draining it so the owner cannot pay fees) but not for theft: it has no authority over the stake or the bunker. Mitigation: keep the fee payer separate from the withdraw key, fund it with small amounts, and switch to another payer if needed; any account can pay.

**Upgradeable builds trust the upgrade authority.** The upgrade authority of an upgradeable program is a single Ed25519 key. Whoever holds it (including a quantum attacker) can replace the program and with it the custodian logic, and then make the PDA sign anything. The devnet demo deployment (`9e8LwVFWLR71rLi1yBCRnfiKHAZap9H4AfSLVkhn9ANC`) is upgradeable, with upgrade authority `3gC3o8VGdeD7c6esCbWV6vVurgZBbKCZ4fx9A56gwDxJ`. Mitigation: a release would be deployed with `--final` (immutable, no upgrade authority). Algorithm changes then do not need upgrades: deploy a v2 program and move each stake's custodian to a v2 bunker (see Migration).

**The setup phase trusts the initializer.** Until Finalize, the initializer alone chooses the keys and the threshold (I16). A bunker that is not finalized can still change, so pointing a stake at it hands control to its initializer. The program refuses Propose/Approve/Execute on un-finalized bunkers (I17), and the CLI refuses an un-finalized bunker as a lock or migration target as a hard error that `--force` cannot override.

**A lost withdraw key strands the funds.** Withdraw and AuthorizeWithdrawer need both the quorum and the stake's withdraw key (I20). This is toly's two-factor model combined with the native stake rules: the quorum alone cannot withdraw (as long as the bunker is not itself the withdraw authority, see below). If the withdraw key is lost, the quorum can still unlock the stake (SetLockup) or move its custodian, but nobody can withdraw or appoint a new withdrawer, because both stake instructions need the current withdrawer's signature. Mitigation: back up the withdraw key as carefully as before; the bunker adds a second factor, it does not replace the first.

**Unlocking hands protection back to the withdraw key.** After the quorum runs SetLockup with `unix_timestamp = 0, epoch = 0` (the CLI's `unlock`), the lockup is no longer in force and the withdraw key alone controls the stake again, including withdrawing and changing the lockup (I20, `unlock_via_set_lockup_then_withdrawer_alone_can_withdraw`). Mitigation: unlock only immediately before you intend to move the funds, and only if you still trust the withdraw key.

**A quorum of Falcon keys alone can unlock or redirect custody.** SetLockup needs only the custodian, so `threshold` Falcon keys (without the withdraw key) can unlock the stake, move its custodian anywhere, or change the bunker's own keys and threshold. They still cannot withdraw or change the withdrawer without the withdraw key. So theft needs both factors, but either factor alone can do damage: the withdraw key alone can grief (above), a quorum alone can remove the bunker's protection or lock the owner out of the bunker. Mitigation: hold the Falcon keys on separate devices or with separate people, which is why the threshold is 2-of-3 by default. The CLI prints a loud warning for any action that ends or shortens the lockup (also when combined with a custodian move) and for lowering the threshold, wherever it shows the action: `propose`, `approve`, `sign`, `execute` and `status`.

**If the bunker is also the withdraw authority, the quorum alone controls the stake.** The stake program treats the custodian's signature as the withdrawer's when they are the same key, so a stake whose withdraw authority is the bunker PDA can be withdrawn by the quorum alone; any signer can fill the "withdrawer" account (test `withdrawer_set_to_the_bunker_outside_the_program_loses_the_second_factor`). That loses the two-factor property, so the program refuses to set it up via AuthorizeWithdrawer (`WithdrawerIsBunker`, I19). The owner can still get there in three ways, none of them open to an attacker with only one factor: (1) at account creation, naming the bunker as withdraw authority; (2) with the withdraw key alone after an unlock (which itself needed the quorum); (3) with both factors, through the program: AuthorizeWithdrawer to a **different** bunker B (the program rejects only its own address; the CLI refuses an off-curve new withdrawer such as a bunker unless `--force` is given), then a SetLockup that moves the custodian to B; from then on B's quorum alone controls the stake (test `both_factors_can_hand_the_stake_to_another_bunker`). Don't. A "post-quantum keys only" stake would be a different mode with different risks and is not what v1 claims.

**Signatures stay valid until the next execution; the two-step path can be stalled, the one-shot cannot.** Every Falcon signature is an approval of `(nonce, action_hash)` and stays valid until an execution moves the nonce (SPEC section 5). Propose needs no Solana signer, so anyone who sees a holder's signature (a Propose that was never landed, a pending file, a one-shot that has not landed yet) can land it as a Propose. That can replace the pending proposal with the one the signature is for, or revive a replaced one. It can never add an approval the key holder did not sign, never exceed the threshold, and never make an action execute twice (I6). Likewise a single malicious key holder can keep replacing the pending proposal, which resets its approvals: the two-step propose / approve / execute path can be stalled this way. It cannot stall the one-shot: Propose and Approve do not move the nonce, so an ExecuteWithSigs carrying `threshold` signatures collected at the current nonce still executes, whatever was proposed in the meantime (I8; shown on devnet with a hostile Propose landing between signature collection and the one-shot, see [DEMO.md](DEMO.md)). Holders can collect signatures on separate devices (`bunker sign`) and anyone can submit the one-shot, so no secret keys need to be on one machine. The cost of this design: proposing something else does not cancel signatures; to cancel, the quorum executes something (for example SetThreshold to the current threshold). The CLI's `propose` prints a loud warning and asks for confirmation (or `--yes`) before it replaces a pending proposal that already has `threshold` approvals, because that proposal stays executable. Mitigation for a malicious holder: use the one-shot path, and replace that holder's key (ReplaceKey, also as a one-shot).

**The Falcon verifier is unaudited; the scheme is not the final standard.** On-chain verification is the `solana-falcon512` crate (0.2.1, by blueshift, MIT on crates.io). It has formal-verification work in its repository but no audit. Signing uses `pqcrypto-falcon` (PQClean). The format is NIST round-3 Falcon-512 (signature header `0x39`, SHAKE256), the same one blueshift and Squads use; it is **not** FIPS 206 (FN-DSA), which is not final. Nothing here is hand-written cryptography. Mitigation: when FN-DSA (or another scheme, or a mix with a hash-based scheme) is ready, deploy a v2 program and migrate custody (see Migration).

**Error codes overlap with the stake program.** Our custom error codes 0–14 overlap the native stake program's `StakeError` codes; for example `Custom(1)` is our `NotFinalized` and the stake program's `LockupInForce`. A tool reading only the code can misreport an attacker's failed withdraw as a bunker error or the other way round. Mitigation: attribute the error to the program that failed, from the transaction logs (the CLI does this; SPEC section 8).

**Phishing: fake bunkers and fake program ids.** Anyone can create a structurally valid bunker with their own keys, or deploy a modified program with the same layout. If a user locks their stake to such a bunker, its owner controls the lockup (they can freeze the stake forever or demand ransom). The CLI checks before lock-stake and before proposing, approving, signing or one-shot executing a custodian move: the target must be a finalized bunker at the correct PDA, and trusted by one of `--expect-key` (the stored keys must be exactly the given public keys), being its initializer, or an explicit `--i-trust-this-bunker` (which prints the key fingerprints). Approvers can pass `--expect-key` to `approve`, `sign` and `execute --oneshot` to pin the new custodian's keys. A program id other than the built-in one needs `--custom-program`. These refusals cannot be downgraded with `--force`, and neither can an RPC error while reading the target. This is a client-side check: someone using another client, or a modified CLI, gets no such protection.

**Other client-side hazards.** Withdrawing to the bunker address strands the lamports (the program cannot move them); AuthorizeWithdrawer to an address that cannot sign (a PDA) strands the stake. The program rejects only the bunker itself as new withdrawer (I19); the CLI refuses both cases unless `--force` is given. Falcon secret keys are plain files (written with mode 0600); there is no hardware-wallet support in this demo.

## Future work

- Mixed-scheme key slots (for example a hash-based Winternitz or SLH-DSA slot next to Falcon), so that a break of one lattice scheme alone is not enough. This would be a v2 program reached by custodian migration.
- FN-DSA (FIPS 206) once final.

## Trusted components

- The Solana runtime and the native stake program's lockup rules. The guarantees above are statements about those rules (SPEC I21) as implemented in the stake program version tested (the LiteSVM-bundled core BPF stake program 5.0.0 for tests, the devnet program for the demo). A future change to the stake program's lockup semantics would change them.
- `solana-falcon512` for verification, `pqcrypto-falcon` / PQClean for signing, SHA-256 via `solana-sha256-hasher` for the action hash.
- The upgrade authority, for as long as the program is upgradeable.
- The initializer, during setup.

## Out of scope

- Validator consensus, vote accounts and vote authorities, leader or network level attacks.
- Other account types (token accounts, nonce accounts, programs' own accounts) and wallets.
- A quantum attacker on other parts of the chain (for example forging fee-payer or validator signatures to censor transactions). The bunker protects one thing: the withdraw / withdrawer / lockup paths of stake accounts that use it.
- Side channels in off-chain signing, and how holders store their Falcon keys.

## Migration path

Custody moves with the quorum alone: Execute a SetLockup action whose `custodian` is the new custodian (for example a bunker of a v2 program that verifies FN-DSA, or a mix of lattice and hash-based schemes). The lockup stays in force, so the stake is never unprotected during the move; afterwards the old bunker can no longer sign for that stake (`migrate_custodian_to_other_pubkey`). The CLI's `migrate-custodian` checks the target bunker with the same trust gate as lock-stake. The mechanism was exercised on devnet by moving a locked stake's custodian to a second bunker of the same program and reading it back ([DEMO.md](DEMO.md), "Execute (migrate custodian)"); a v2 program does not exist yet, but the move to its bunker would be the same SetLockup.

## Not claimed

No claim of being "quantum-proof" or "quantum-safe". The program is unaudited and deployed only on devnet. It narrows one attack (a stolen or forged withdraw key) on one kind of account; it does not make Solana, or any wallet, post-quantum secure.
