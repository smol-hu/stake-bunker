# Devnet demo

> **Unaudited. Devnet demo only. Do not use with real funds.**

A stake account whose lockup custodian is a program-derived address (the "bunker") that acts only when 2 of 3 Falcon-512 signatures approve. This page is a real devnet run, not a mock.

- Program id (devnet): `9e8LwVFWLR71rLi1yBCRnfiKHAZap9H4AfSLVkhn9ANC` ([explorer](https://explorer.solana.com/address/9e8LwVFWLR71rLi1yBCRnfiKHAZap9H4AfSLVkhn9ANC?cluster=devnet))
- Deployed upgradeable (not `--final`); upgrade authority is the deployer key `3gC3o8VGdeD7c6esCbWV6vVurgZBbKCZ4fx9A56gwDxJ`. Anyone trusting this deployment must trust that key, or wait for an immutable redeploy.
- Upgraded in place on 2026-12-07 to the execution-nonce build (SPEC section 5; [upgrade tx](https://explorer.solana.com/tx/3ot7T2CkBFYCYiAhPXLJNcYFGBb97dpGzNjCXrXv9x6Ci4azL4DWyyKYohtSUaWsCpUmeSQga77eNGkGWMrJssTQ?cluster=devnet)). `.so` size 135,752 bytes. The CLI's built-in program id is this one; any other id needs `--custom-program`.

## Verify the deployment

The deployed program is byte-for-byte the program built from this repository:

- sha256 of the deployed `.so`: `bf3b0ae2c3e4b63ab35e0ea084778262405ca59acd7a1f69812506217fe154cc` (135,752 bytes)
- program source: the `program/` and `core/` directories of this repository (unchanged since the 2026-12-07 devnet upgrade). A fresh clone of this repository builds the same hash.
- toolchain: Agave 4.4.2 (`solana-cli 4.4.2`), cargo-build-sbf 4.5.0 with platform-tools v1.57 (its Rust 1.95.0 builds the program); host Rust 1.100.1 (`rust-toolchain.toml`, used for the CLI and tests); Ubuntu 26.04 under WSL2, x86_64.

To compare (reading the program account is free):

```
cargo build-sbf --manifest-path program/Cargo.toml
solana program dump 9e8LwVFWLR71rLi1yBCRnfiKHAZap9H4AfSLVkhn9ANC deployed.so -u devnet
sha256sum deployed.so target/deploy/stake_bunker_program.so      # both must print the hash above
```

(With `scripts/w`, the build output is in `~/cargo-target/stake-bunker/deploy/` inside WSL instead of `target/deploy/`.) A different platform-tools version can produce a different binary; use the versions above. The deployment is upgradeable, so the comparison holds only until the next upgrade: rerun it before relying on it.

## Reproduce

Needs the toolchain from the README Quickstart and a devnet keypair with about 0.2 SOL per run (no faucet needed per run; the stake uses 0.1 SOL, mostly left in the stake account). The fee payer is the Solana CLI config's keypair (`solana config get keypair`) unless `DEPLOYER=<keypair.json>` is set. The script builds the CLI (incrementally) first.

```
bash scripts/devnet-demo.sh                  # Linux, from the repository root
scripts/w bash scripts/devnet-demo.sh        # Windows Git Bash (runs it in WSL)
```

Every run makes fresh Falcon keys, a fresh withdraw key and a fresh bunker in a temp dir outside the repo. The script stops with an error if a happy-path step fails or an attacker step succeeds. The full log of the run quoted below is [demo-log.txt](demo-log.txt) (public keys, signatures and file names only; the throwaway secret keys never leave the temp dir).

## What the demo does

Devnet's minimum delegation is 1 SOL and activation takes a full epoch (about 2 days), so a delegated stake cannot be withdrawn from in a demo. The demo uses a **created but undelegated** stake account (`solana create-stake-account`): it has a real lockup, a real withdraw key and real lamports, and the stake program lets its balance above the rent reserve be withdrawn at once, so the withdraw, authorize-withdrawer and set-lockup rules can all be exercised without waiting (the staker path is not; see Caveats). A delegated stake should behave the same for these checks (per stake program rules; not exercised on devnet); `bunker create-stake --vote <vote account>` creates one (1 SOL minimum), it just cannot be withdrawn until it has been deactivated.

1. 3 Falcon keys; `bunker init --threshold 2` (Init, 3 AddKey, Finalize); the CLI re-reads the bunker from chain and verifies it.
2. `bunker lock-stake --expect-key ...` sets lockup to the far future with the bunker as custodian.
3. Attacker who holds only the stake's withdraw key tries withdraw, authorize-withdrawer and set-lockup. Each lands on chain as a failed transaction.
4. Happy path A: propose, approve, execute a 0.01 SOL withdraw (legacy transactions).
5. Happy path B, signatures collected on separate devices: key 0 writes the proposal file with its signature (`propose --file-only`, nothing sent); key 1 checks the file's action and adds its signature (`bunker sign`, nothing sent); then key 2 acts as a **hostile holder** and lands a Propose for something else; finally `execute --oneshot` on a machine with no Falcon secret keys sends `ExecuteWithSigs` with the two collected signatures in a single v1 transaction. It executes: a single key's Propose does not move the nonce, so it cannot invalidate collected signatures (SPEC I8).
6. `migrate-custodian` to a second bunker of the same program, created by the same user (trust gate: initializer path), then the stake's custodian is read back. A move to a future v2 program's bunker is the same SetLockup.

Note on the attacker errors: the rejection comes from the native stake program (the lockup rules), not from our program, because the custodian signature the stake program needs can only be produced by the bunker PDA, which signs only inside `Execute`/`ExecuteWithSigs` after quorum checks. That is the design: the bunker is the custodian, so a thief holding only the withdraw key cannot move funds out or change the withdrawer or the lockup.

## Transcript excerpt (run of 2026-12-07, execution-nonce build)

Bunker `3CAynDjQ8Qac7VsVRqJNM5g9UJ6Ncizte4n1TKN6K3bD`, stake `44CtQrEMLb8GuSbGSzfHuNWnGfzFYJ92XohyyoaJGrdx`, second bunker `EdVmP5Y6773oBFNJswwrVyd2aLGVgr1zGQiyEUXKodkZ`.

```
$ bunker lock-stake --bunker 3CAy... --stake 44Ct... --withdrawer withdrawer.keypair.json --expect-key k0.falcon.pub ...
stake 44Ct... is now locked with custodian 3CAy...
Lockup Timestamp: UnixTimestamp 9223372036854775807
Lockup Custodian: 3CAynDjQ8Qac7VsVRqJNM5g9UJ6Ncizte4n1TKN6K3bD

== attacker (withdraw key only; cli/examples/attacker.rs, sent with skip-preflight) ==
attacker withdraw     -> failed on chain as expected: InstructionError(0, Custom(1))   (stake program LockupInForce)
  https://explorer.solana.com/tx/4AskTQHY1Hak4bq9tPYKnX8Dwa9YY3FLehF25F4YVVUm4NFgJs84vB7GYFRBhFANQN7LEpKsNA2bR3t7Lp58gVNA?cluster=devnet
attacker authorize    -> failed on chain as expected: InstructionError(0, Custom(7))   (stake program CustodianMissing)
  https://explorer.solana.com/tx/AZXwgsgzJNEY6uKfHDH7xoohMdRe68DZzYkqRTw4AVz5MPkewHEkTFKD3UzYXYzvhAejSaH5x7FSntyeRwzxe2y?cluster=devnet
attacker set-lockup   -> failed on chain as expected: InstructionError(0, MissingRequiredSignature)
  https://explorer.solana.com/tx/3TC72Zwjhnh7L2dGgHS4Q4ewdExZ9fFvUf92dbtUj8jvmBTtoeKy2Vd3C4S3QtyMe8ego9yc7Zy9sAVA8pHPBuM2?cluster=devnet

== happy path A ==
bunker propose --key k0.falcon withdraw --stake 44Ct... --to <recipient> --lamports 10000000   -> proposed by key 0
bunker approve --key k1.falcon --yes                                                          -> approved by key 1 (2 of 2 approvals)
bunker execute --withdrawer withdrawer.keypair.json                                           -> executed (recipient has 0.01 SOL)

== happy path B: collect on separate devices, hostile Propose in between, one v1 tx ==
bunker propose --key k0.falcon --file-only withdraw ...    -> wrote 3CAy....pending.json with key 0's signature (nonce 1); no transaction sent
bunker sign --key k1.falcon --yes                          -> signed by key 1; 2 of 2 signatures collected
bunker propose --key k2.falcon ... --lamports 1            -> (hostile) proposed by key 2: lands, replaces the pending proposal
bunker execute --oneshot --yes   (no --key: collected signatures only; v1 tx, 1886 bytes)  -> executed (recipient has 0.02 SOL)

== migrate ==
bunker propose/approve/execute migrate-custodian --new-custodian EdVm...                      -> stake custodian is now EdVm...
```

(All three attacker transactions are built by `cli/examples/attacker.rs`: it takes the signature from its own send and exits non-zero unless the on-chain error is exactly the expected one; the script then re-reads the transaction from chain and compares the error again. The `solana` CLI cannot be used for this because it refuses set-lockup client-side and does not print a signature for failed sends.)

Explorer links of this run's other transactions:

| tx | link |
|---|---|
| Init | https://explorer.solana.com/tx/4N7vMMMKmxsKeP9S27fcCqJCxvjhWzmu5EkDg7HJMSG23drhnjTgNhZ8YFGSM2xCR7NspkU575XThvgdcDGMmYtS?cluster=devnet |
| Finalize | https://explorer.solana.com/tx/JeAJ2Ej23CDGF4RngBGdAVibdmoHHnL9aT3pREisXQU3GhJmDN4nFN7Ub9sumDGKWj5ByQVjSg1kfDvQgkAYp52?cluster=devnet |
| LockStake | https://explorer.solana.com/tx/fNQy7XYqUNgHwpNBw1Pdp8rnzESyUy5Lj5tEjdMciU47HQdWPXjSgik516dP5kcAH2rKiXwxUZFPBbzqpkuJGdy?cluster=devnet |
| Propose | https://explorer.solana.com/tx/2iiLz8JoDdoJdyut56RphJh1xBovgag1DFF67rCYKWYBUVBt2KRQgDYo2KzcNRjhL1JbnAkxq4UYTT9yN8ykWM8m?cluster=devnet |
| Approve | https://explorer.solana.com/tx/5aCfznxyBNEJ8Spubokg2zr9YvMCA9f5B2oTTjTaLxMs9FSVPQgWMQBzd8geddWjD526KsP9hkVjjVJLiVHQEN1X?cluster=devnet |
| Execute (Withdraw) | https://explorer.solana.com/tx/35JB4uEzR1Y8kmKhwGkw5qxoSLQwoQoQ6xP8zYLARNsSx6Urzefi79TvaoEkRLM3LGnsPmC9E3zVTHUXi8w2HXZ1?cluster=devnet |
| Hostile Propose (key 2, between collection and one-shot) | https://explorer.solana.com/tx/4tJXpqybNqFTb2SYPqn87aQUCz5T4GofX5HpihAFfEP2vM39TrwbCiw3bJCXhfMG7Qf1Lbd1Bpv6QiRSgzfYZXiJ?cluster=devnet |
| ExecuteWithSigs, 2 collected signatures (v1) | https://explorer.solana.com/tx/4T8QvrZnefR1fSBiF7qCkXxF8zSkoYKfJBVR49gbMDFV1E19BAWskCUEzqPLAP4LkZAZF9i5PxLPYZpF8xYYsP3Z?cluster=devnet |
| Execute (migrate custodian) | https://explorer.solana.com/tx/4bZW5hBpmTBzKz1hDfsJMpppMQx1TDogP3mjFGEb8dnv1aB4tEHcNM32KBUGbXR1fVAKXhMeLqpcNBu89Nit4uYd?cluster=devnet |

## Measured compute units and transaction size

Compute units from `meta.computeUnitsConsumed` of the landed transactions; bytes are the serialized transaction. "This run" is the execution-nonce build above (where a row has several transactions in the run, their range). The last column is the range over 5 full runs of the previous build (before the 2026-12-07 nonce change), kept because Falcon verification cost varies by roughly 10k CU per signature between runs and one run says little about the spread. Transaction sizes did not change.

| Instruction | CU, this run | CU, 5 runs of the previous build | tx bytes |
|---|---|---|---|
| InitBunker | 22,498 / 23,998 | 22,498 to 28,498 | 272 |
| AddKey (each of 3) | 46,065 to 46,117 | 46,065 to 46,117 | 1,103 |
| Finalize | 359 | 359 | 204 |
| Propose (Falcon verify; 3 in this run) | 173,872 to 183,627 | 173,492 to 183,698 | 943 |
| Approve (Falcon verify; 2 in this run) | 183,292 to 183,388 | 173,748 to 183,909 | 911 |
| Execute, Withdraw | 9,213 | 9,202 | 578 |
| Execute, SetLockup (migrate custodian) | 11,519 | 11,508 | 377 |
| ExecuteWithSigs, Withdraw, 2 signatures (v1) | 355,350 | 365,054 to 375,268 | 1,886 |
| lock-stake (stake SetLockup, for reference) | 9,603 | 9,603 | 354 |
| attacker withdraw / authorize / set_lockup (failed) | 7,059 / 6,773 / 5,667 | same | 410 / 372 / 322 |

Execute now also moves the nonce, which costs about 11 CU. Propose and Approve are priced as 400,000 CU limits by the CLI and the one-shot as `min(200,000 per signature + 100,000, 1,400,000)`; the 3-signature variant was measured in tests only (about 576k CU, 3,117 bytes).

## v1 transactions and loaded-accounts-data-size

The one-shot path is a v1 transaction (limit 4096 bytes; 1,886 bytes here). Finding on devnet (epoch 1227, confirmed again in this run): a v1 transaction needs an **explicit** loaded-accounts-data-size limit, and the CLI's default of 512 KiB (524,288) is accepted; the one-shot executed on chain (`version: 1`) in all runs. Limits of 100,000, 340,000 and 360,000 were rejected (`Transaction exceeded max loaded accounts data size cap`), the same result as on the local test validator (minimum between 360k and 380k, mostly the stake program plus ours at 135 KB). The probe runs in every demo run (informational, step 6 of the script). Override with `--loaded-accounts-data-size N` if programs grow.

## Caveats

- The staker role is out of scope. `Authorize(Staker)` needs only the withdraw key's signature and has no lockup check, so a withdraw-key thief can take the staker role and deactivate, redelegate (for example to a 100%-commission validator) or split the stake. They still cannot move funds out or change the withdrawer or lockup. Staker griefing is possible; see [THREAT_MODEL.md](THREAT_MODEL.md).
- Unaudited, devnet only. The deployment is upgradeable by the deployer key.
- The demo stake is undelegated (see above); delegation/cooldown timing was not exercised.
- Not claimed: any security property beyond what [SPEC.md](SPEC.md) and [THREAT_MODEL.md](THREAT_MODEL.md) state, with the tests they cite.
