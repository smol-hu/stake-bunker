# stake-bunker

> **Unaudited. Devnet demo only. Do not use with real funds.**

stake-bunker puts a Solana stake account's lockup custodian behind a 2-of-3 quorum of Falcon-512 (post-quantum signature) keys. The custodian is a program-derived address that signs only after enough of its registered Falcon keys approve the exact action. While the lockup is in force, withdrawing, changing the withdraw authority and changing the lockup all need that signature, so someone who steals or forges the stake's ordinary Ed25519 withdraw key still cannot move the funds. It protects the withdraw and lockup paths of stake accounts that use it, nothing else; see the [threat model](docs/THREAT_MODEL.md) for what it does not stop (for example, a withdraw-key thief can still take the staker role and redelegate).

This implements toly's bunker mode for Solana stake ([post](https://x.com/i/status/2127448554340041174), 2026-11-30): a 2-of-3 PQC multisig controls the stake's lockup custodian. In his words: "Pqc attacker needs to break your normal rock solid cold storage withdrawal key and the pqc key, and you don’t risk the withdrawals on the new pqc cryptography." That last point is why v1 keeps both factors: the Falcon quorum alone cannot withdraw, and the program refuses to make itself the withdraw authority. toly's post names a Squads multisig as the custodian, and Squads has a product proof of concept; this repository is a small, standalone, open custodian program for the same idea, with a frozen spec, tests and devnet attacker transactions, meant as a reference alongside it, not a competitor.

Prior work: Squads tested a Falcon-512 multisig vote on mainnet on 2026-10-13; blueshift implemented on-chain Falcon-512 ([`solana-falcon512`](https://crates.io/crates/solana-falcon512), used here as a crates.io dependency) and Winternitz verification. No cryptography is implemented here. Related work: other teams are prototyping vaults that mix several post-quantum schemes (ML-DSA, FN-DSA, SLH-DSA).

## How it works

```
 setup (once)                                   stake account
 ------------                                   -------------
 InitBunker  -> AddKey x3 -> Finalize           withdrawer = your Ed25519 key (cold)
 bunker PDA = [b"bunker", initializer, id]      staker     = your key
                                                lockup     = (i64::MAX, u64::MAX, custodian = bunker PDA)

 each action (withdraw, change withdrawer, change lockup / custodian, replace key, set threshold)
 ---------------------------------------------------------------------------------------------
 holders sign  msg = "stake-bunker v1" | program_id | bunker | nonce | sha256(action)   (Falcon-512)

   legacy txs (<= 1232 B):  Propose(hash, sig #1) -> Approve(sig #2) -> Execute(action bytes)
   one v1 tx  (<= 4096 B):  ExecuteWithSigs(sig #1, sig #2, action bytes)   (sigs may be collected on separate devices)

 Execute: >= threshold distinct keys approved?  sha256(bytes) == approved hash?  accounts match the action?
          -> nonce += 1 (kills every signature made at the old nonce)
          -> CPI into the stake program, bunker PDA signs as custodian (invoke_signed)
             Withdraw / AuthorizeWithdrawer also need the withdraw key's signature in the same tx

 attacker with only the withdraw key -> stake program: LockupInForce / CustodianMissing / MissingRequiredSignature
```

Only executions move the nonce, so no signature counts toward two executions, and no single key holder can invalidate signatures the others have collected (the one-shot still goes through). The exact rules, account layout, instruction formats and the numbered invariants with the tests that pin them are in [docs/SPEC.md](docs/SPEC.md).

## Quickstart

Linux (tested on Ubuntu 26.04 under WSL2; macOS untested) with Rust and the Agave (Solana) CLI, which provides `cargo build-sbf` and `solana-test-validator`. Tested with Rust 1.100.1 (pinned in `rust-toolchain.toml`; rustup installs it on first use), Agave 4.4.2, cargo-build-sbf 4.5.0 (platform-tools v1.57). From the repository root:

```
cargo build-sbf --manifest-path program/Cargo.toml    # the program: target/deploy/stake_bunker_program.so
cargo build-sbf --manifest-path verifier/Cargo.toml   # falcon-verify (used by the Lean build): target/deploy/falcon_verify.so
cargo test --workspace                                 # LiteSVM program and verifier tests, core, CLI unit tests (need both .so)
cargo test -p stake-bunker-cli -- --ignored --test-threads=1   # CLI against solana-test-validator (a few minutes)
cargo build --release -p stake-bunker-cli              # the `bunker` CLI: target/release/bunker
```

Windows: native builds are not supported (the C build of `pqcrypto-falcon` failed there); use WSL2. `scripts/setup-wsl.sh` installs the build packages, Rust and the Agave CLI inside WSL (Ubuntu), and from Git Bash `scripts/w <cmd>` runs a command there at the repository root, for example `scripts/w cargo test --workspace` (build output then goes to `~/cargo-target/stake-bunker` inside WSL).

Devnet use with the CLI (built-in program id is the devnet deployment; uses your Solana CLI config for `--url` and `--keypair` unless given):

```
bunker keygen --out k0.falcon                  # also k1, k2; writes <out> (secret, 0600) and <out>.pub
bunker init --threshold 2 --key k0.falcon.pub --key k1.falcon.pub --key k2.falcon.pub   # prints the <BUNKER> address

# a stake account whose staker and withdraw key is withdrawer.keypair.json (kept cold in real use)
solana-keygen new --no-bip39-passphrase -o withdrawer.keypair.json
solana-keygen new --no-bip39-passphrase -o stake.keypair.json            # <STAKE> = solana address -k stake.keypair.json
solana create-stake-account stake.keypair.json 0.1 --withdraw-authority withdrawer.keypair.json --stake-authority withdrawer.keypair.json
#   (or a delegated one: bunker create-stake --bunker <BUNKER> --sol 1 --vote <VOTE_ACCOUNT> --withdrawer withdrawer.keypair.json)

bunker lock-stake --bunker <BUNKER> --stake <STAKE> --withdrawer withdrawer.keypair.json \
    --expect-key k0.falcon.pub --expect-key k1.falcon.pub --expect-key k2.falcon.pub

bunker propose --bunker <BUNKER> --key k0.falcon withdraw --stake <STAKE> --to <TO> --lamports 10000000
bunker approve --bunker <BUNKER> --key k1.falcon
bunker execute --bunker <BUNKER> --withdrawer withdrawer.keypair.json

# or in one v1 transaction, collecting signatures on separate devices:
bunker propose --bunker <BUNKER> --key k0.falcon --file-only withdraw --stake <STAKE> --to <TO> --lamports 10000000   # device 0
bunker sign --bunker <BUNKER> --key k1.falcon        # device 1, after copying <BUNKER>.pending.json there
bunker execute --bunker <BUNKER> --withdrawer withdrawer.keypair.json --oneshot                                     # anyone
```

The CLI writes `<BUNKER>.json` (init record) and `<BUNKER>.pending.json` (the proposal and its collected signatures) to the current directory; neither holds a secret key. Other actions: `authorize-withdrawer`, `unlock`, `migrate-custodian`, `replace-key`, `set-threshold`; `bunker status --bunker <BUNKER>` shows the state. Signatures stay valid until the next execution; proposing something else does not cancel them (execute something, for example `set-threshold` to the current value, to cancel), and `propose` warns and asks before it replaces a proposal that already has enough approvals. `bunker --help` lists the flags. The full scripted devnet run (including the attacker attempts) is `scripts/devnet-demo.sh`.

## Measured

From landed devnet transactions (full table, explorer links and the run log: [docs/DEMO.md](docs/DEMO.md)). Falcon verification varies by about 10k CU per signature between runs, so the verify rows give the range over this deployment's run and 5 runs of the previous build.

| Instruction | CU | tx bytes |
|---|---|---|
| InitBunker | 22,498 to 28,498 | 272 |
| AddKey (each of 3) | 46,065 to 46,117 | 1,103 |
| Finalize | 359 | 204 |
| Propose (Falcon verify) | 173,492 to 183,698 | 943 |
| Approve (Falcon verify) | 173,748 to 183,909 | 911 |
| Execute, Withdraw | 9,213 | 578 |
| Execute, SetLockup (migrate custodian) | 11,519 | 377 |
| ExecuteWithSigs, Withdraw, 2 signatures (v1) | 355,350 to 375,268 | 1,886 |

The 3-signature one-shot was measured in tests only (about 576k CU, 3,117 bytes). A v1 transaction needs an explicit loaded-accounts-data-size limit; the CLI sets 512 KiB (360,000 was rejected on devnet). The program `.so` is 135,752 bytes.

## Lean build

`lean/` holds a second build of the same program, written in Lean 4 and compiled to sBPF with [lean-svm](https://github.com/aeyakovenko/lean-svm). It calls a small Rust program, `falcon-verify` (`verifier/`), for Falcon verification, so five of the seven instructions carry one extra account (SPEC Appendix A). The same LiteSVM test suite passes against both builds. It is deployed on devnet as `DpYnhiu1auwMJtEYmefkSKDVw82aFmGSMArnG7XzEp55`, with `falcon-verify` at `7kU2N9ZLbjvFLBUnMD3PLQqsD65TAH8JUyzkz7utDymX`, both upgradeable; the deployed bytes are the current `--certify` build ([demo log](docs/demo-log-lean.txt)).

Proved in Lean, with the exact scope in [docs/LEAN.md](docs/LEAN.md):

- SPEC invariants I1 to I3, I5 to I8 and I15 to I17, stated about a state-machine model of the program. The model is not proved to match the code.
- About the handler code itself: the verifier CPIs target only the pinned `falcon-verify` (function-level). Execute makes no CPI unless a proposal is pending, the quorum is met and the hash matches. ExecuteWithSigs makes no CPI with fewer signature entries than the threshold (count only, not validity). A successful Execute bumps the nonce by exactly one, under a stated assumption about the CPI callee.
- `cpiVerify` returns true only if, in lean-svm's model, the return-data answer to its own CPI to the pinned verifier is `[1]` (assuming Agave's 1024-byte return-data cap; function-level; says nothing about what code runs at `VERIFIER_ID`).
- `verifySlot`, and so Approve and Propose, succeed only if that answer was `[1]` to a request carrying exactly the bunker's stored key for the named slot, the instruction's signature and the approval message over the program id, bunker, nonce and hash, all read in the state the handler (for `verifySlot`, the function) starts in (same cap; layout and stack hypotheses; for `verifySlot` alone also the pinned verifier key and a slot below 3). ExecuteWithSigs runs each entry through `verifySlot`, but no statement covers its whole loop.

Not proved: that the code implements the model, signature validity and the verifier requests as a whole on the one-shot path, the stake CPI's target, and anything about `falcon-verify` itself. The trust base (Lean kernel, parts of lean-svm, `falcon-verify`, the stake program, Agave, upgrade keys) is listed in docs/LEAN.md. The `--certify` build is 21,976 bytes against 135,752 for the Rust `.so`, and needs a few thousand CU more per signature. The 3-signature one-shot, the largest shape, used up to about 604k CU in tests (596k for Rust); the CLI gives it 700k.

```
bash scripts/setup-lean.sh             # once: elan and lean-svm
bash scripts/build-lean.sh LeanBunker.Entrypoint LeanBunker.Entrypoint.entrypoint lean_bunker --certify
bash scripts/build-lean.sh LeanBunkerTest.FakeVerifier LeanBunkerTest.FakeVerifier.entrypoint fake_verifier
cargo build-sbf --manifest-path verifier/Cargo.toml
BUNKER_VARIANT=lean cargo test -p stake-bunker-program
```

Full steps, the target directory and the sha256 of each build of the current source: [docs/LEAN.md, section 6](docs/LEAN.md#6-build-and-reproduce). The devnet programs match those shas.

The `bunker` CLI talks to a lean-bunker deployment with `--program-id <id> --custom-program --verifier 7kU2N9ZLbjvFLBUnMD3PLQqsD65TAH8JUyzkz7utDymX`.

## Documents

- [docs/SPEC.md](docs/SPEC.md): normative specification and invariants I1 to I26, each mapped to tests; Appendix A for the Lean build
- [docs/THREAT_MODEL.md](docs/THREAT_MODEL.md): what it blocks, what it does not, trust assumptions, migration path
- [docs/DEMO.md](docs/DEMO.md): the devnet run, explorer links, measurements
- [docs/LEAN.md](docs/LEAN.md): the Lean build, what is proved and what is not, trust base, reproducible build, measurements

## License

Licensed under either of [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option. Dependencies keep their own licenses (for example `solana-falcon512` is MIT, `pqcrypto-falcon` is MIT OR Apache-2.0).

## Future work

- Mixed-scheme key slots (for example a Winternitz or SLH-DSA slot next to Falcon), as a v2 program that existing stakes reach by custodian migration.
- FN-DSA (FIPS 206) once final; an immutable (`--final`) release after review.

## Status

Devnet demo. Program id `9e8LwVFWLR71rLi1yBCRnfiKHAZap9H4AfSLVkhn9ANC`, deployed **upgradeable** (the upgrade authority is a single Ed25519 key; see the threat model). Unaudited, including the Falcon verifier dependency. Falcon-512 here is the NIST round-3 format, not FIPS 206 (FN-DSA). Do not use with real funds.
