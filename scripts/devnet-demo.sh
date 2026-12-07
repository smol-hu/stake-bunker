#!/usr/bin/env bash
# Devnet demo: bunker full flow, attacker attempts that must fail on chain, custodian migration.
# Run from the repo root inside WSL:   scripts/w bash scripts/devnet-demo.sh
# Fresh keys and a fresh bunker every run, in a temp dir outside the repo.
# Needs: a funded devnet fee payer (DEPLOYER=<keypair.json>, default: the Solana CLI config's
# keypair, `solana config get keypair`), about 0.2 SOL per run.
# VARIANT=lean LEAN_PROGRAM_ID=<id> runs it against a lean-bunker deployment instead (docs/LEAN.md):
# every CLI call then gets --program-id <id> --custom-program --verifier <VERIFIER_ID>
# (default: the pinned falcon-verify id). Unset or VARIANT=rust: the built-in Rust program.
# UNAUDITED. DEVNET ONLY. Do not use with real funds.
set -euo pipefail

VARIANT=${VARIANT:-rust}
LEAN_ARGS=()
case "$VARIANT" in
  rust) ;;
  lean)
    : "${LEAN_PROGRAM_ID:?VARIANT=lean needs LEAN_PROGRAM_ID=<lean-bunker program id>}"
    LEAN_ARGS=(--program-id "$LEAN_PROGRAM_ID" --custom-program
      --verifier "${VERIFIER_ID:-7kU2N9ZLbjvFLBUnMD3PLQqsD65TAH8JUyzkz7utDymX}") ;;
  *) echo "VARIANT must be unset, rust or lean; got $VARIANT" >&2; exit 1 ;;
esac

CLUSTER=devnet
DEPLOYER=${DEPLOYER:-$(solana config get keypair | sed 's/^Key Path: *//')}
[ -f "$DEPLOYER" ] || { echo "fee payer keypair $DEPLOYER not found; set DEPLOYER=<keypair.json>" >&2; exit 1; }
HERE=$(cd "$(dirname "$0")" && pwd)
REPO=$(cd "$HERE/.." && pwd)
TARGET=${CARGO_TARGET_DIR:-$REPO/target}
# Always (re)build: cargo is incremental, so this is quick when nothing changed and never runs a
# stale binary. Set BUNKER / ATTACKER to use prebuilt binaries instead.
if [ -z "${BUNKER:-}" ] || [ -z "${ATTACKER:-}" ]; then
  (cd "$REPO" && cargo build --release -p stake-bunker-cli --bin bunker --example attacker)
fi
BUNKER=${BUNKER:-$TARGET/release/bunker}
ATTACKER=${ATTACKER:-$TARGET/release/examples/attacker}
T=$(mktemp -d /tmp/bunker-demo.XXXXXX)   # outside the repo; holds this run's throwaway keys
chmod 700 "$T"
cd "$T"
TXS="$T/txs.tsv"; : > "$TXS"
STAKE_SOL=${STAKE_SOL:-0.1}
EXPLORER="https://explorer.solana.com/tx"

sol() { solana -u "$CLUSTER" -k "$DEPLOYER" "$@"; }
bk()  { "$BUNKER" --url "https://api.devnet.solana.com" --keypair "$DEPLOYER" ${LEAN_ARGS[@]+"${LEAN_ARGS[@]}"} "$@"; }
link() { echo "$EXPLORER/$1?cluster=$CLUSTER"; }
say() { printf '\n==== %s\n' "$*"; }
# record "label<TAB>sig" for every `tx: <sig>` line the CLI printed in $1 (labels in $labels)
record() { local out=$1 i=0 sig
  while read -r sig; do echo -e "${labels[$i]:-tx}	$sig" >> "$TXS"; i=$((i+1)); done \
    < <(grep -o '^tx: [1-9A-HJ-NP-Za-km-z]*' "$out" | cut -d' ' -f2); }
# run a bunker step that must succeed; label(s) name the tx(s) it sends
step() { local -a labels; IFS=, read -ra labels <<< "$1"; shift
  echo "\$ bunker $*"; bk "$@" 2>&1 | tee "$T/out.txt"; [ "${PIPESTATUS[0]}" -eq 0 ] || { echo "FAIL: step failed" >&2; exit 1; }
  record "$T/out.txt"; }
# an attacker attempt (withdraw key only): sent with skip-preflight so it lands as a FAILED tx.
# The example binary takes the signature from its own send and exits 0 only if the on-chain error
# is exactly the expected one for that attack; we then re-read the tx from chain and check again.
attack() { local label=$1 kind=$2 expect=$3 other=$4
  echo "\$ attacker $kind  (withdraw key only, no custodian)"
  "$ATTACKER" "https://api.devnet.solana.com" "$DEPLOYER" "$STAKE" withdrawer.keypair.json "$kind" "$other" > "$T/atk.txt" \
    || { cat "$T/atk.txt"; echo "FAIL: attacker step '$label' did not fail with the expected error" >&2; exit 1; }
  cat "$T/atk.txt"
  local sig; sig=$(head -n1 "$T/atk.txt")
  if grep -qF "$sig" "$TXS"; then echo "FAIL: signature $sig already recorded" >&2; exit 1; fi
  local st; st=$(python3 "$HERE/devnet_tx.py" stats "$sig")
  echo "$st" | python3 -c 'import json,sys; e=json.load(sys.stdin)["err"]; want=json.loads(sys.argv[1]); sys.exit(0 if e==want else 1)' "$expect" \
    || { echo "FAIL: on-chain error of $sig is not $expect: $st" >&2; exit 1; }
  echo "attacker tx FAILED on chain as expected: $(link "$sig")"; echo "  $st"
  sol confirm -v "$sig" 2>&1 | grep -E "Program log|failed" | head -6 || true
  echo -e "$label	$sig" >> "$TXS"; }

echo "UNAUDITED. DEVNET DEMO ONLY. Do not use with real funds."
echo "payer: $(sol address)   balance: $(sol balance)   workdir: $T"
if [ "$VARIANT" = lean ]; then echo "lean-bunker build: ${LEAN_ARGS[*]}"; fi

say "1. keys: three Falcon-512 keys, a stake withdraw key, a recipient"
for i in 0 1 2; do bk keygen --out "k$i.falcon" | sed 's/^/  /'; done
solana-keygen new --no-bip39-passphrase -s -o withdrawer.keypair.json >/dev/null
solana-keygen new --no-bip39-passphrase -s -o recipient.keypair.json >/dev/null
WITHDRAWER_PK=$(solana address -k withdrawer.keypair.json)
RECIPIENT=$(solana address -k recipient.keypair.json)
echo "stake withdraw key: $WITHDRAWER_PK   recipient: $RECIPIENT"

say "2. init bunker (2 of 3), verified on chain"
step Init,AddKey0,AddKey1,AddKey2,Finalize init --threshold 2 --key k0.falcon.pub --key k1.falcon.pub --key k2.falcon.pub
BUNKER_ADDR=$(grep '^bunker address:' "$T/out.txt" | awk '{print $3}')
echo "bunker: $BUNKER_ADDR"

say "3. stake account (initialized, undelegated: fully withdrawable without waiting an epoch) and lock it to the bunker"
solana-keygen new --no-bip39-passphrase -s -o stake.keypair.json >/dev/null
sol create-stake-account stake.keypair.json "$STAKE_SOL" --withdraw-authority withdrawer.keypair.json --stake-authority withdrawer.keypair.json
STAKE=$(solana address -k stake.keypair.json)
step LockStake lock-stake --bunker "$BUNKER_ADDR" --stake "$STAKE" --withdrawer withdrawer.keypair.json \
  --expect-key k0.falcon.pub --expect-key k1.falcon.pub --expect-key k2.falcon.pub
sol stake-account "$STAKE" | grep -E "Custodian|Lockup|Withdraw Authority|Balance"

say "4. ATTACKER with the withdraw key only (no custodian): every attempt must fail"
attack AttackerWithdraw withdraw '{"InstructionError":[0,{"Custom":1}]}' "$RECIPIENT"
attack AttackerAuthorize authorize '{"InstructionError":[0,{"Custom":7}]}' "$RECIPIENT"
attack AttackerSetLockup set-lockup '{"InstructionError":[0,"MissingRequiredSignature"]}' "$RECIPIENT"
echo "recipient balance after attacks: $(sol balance "$RECIPIENT" 2>&1 || true)"

say "5. HAPPY PATH A: propose, approve, execute (legacy txs)"
step Propose propose --bunker "$BUNKER_ADDR" --key k0.falcon withdraw --stake "$STAKE" --to "$RECIPIENT" --lamports 10000000
bk status --bunker "$BUNKER_ADDR" | sed -n 1,12p
step Approve approve --bunker "$BUNKER_ADDR" --key k1.falcon --yes
step Execute execute --bunker "$BUNKER_ADDR" --withdrawer withdrawer.keypair.json
[ "$(sol balance "$RECIPIENT" --lamports | awk '{print $1}')" = 10000000 ] || { echo "FAIL: recipient balance" >&2; exit 1; }
echo "recipient received 0.01 SOL"

say "6. HAPPY PATH B: signatures collected on separate devices, then ONE v1 transaction (ExecuteWithSigs)"
echo "-- device of key 0: write the proposal file with its own signature (nothing is sent)"
bk propose --bunker "$BUNKER_ADDR" --key k0.falcon --file-only withdraw --stake "$STAKE" --to "$RECIPIENT" --lamports 10000000
echo "-- device of key 1: check the file's action and add its signature (nothing is sent)"
echo "\$ bunker sign --bunker $BUNKER_ADDR --key k1.falcon --yes"
bk sign --bunker "$BUNKER_ADDR" --key k1.falcon --yes || { echo "FAIL: sign" >&2; exit 1; }
echo "-- a single (hostile) key holder proposes something else in the meantime: it lands, but cannot stop the one-shot"
step HostilePropose propose --bunker "$BUNKER_ADDR" --key k2.falcon --pending "$T/hostile.pending.json" withdraw --stake "$STAKE" --to "$WITHDRAWER_PK" --lamports 1
echo "-- loaded-accounts-data-size probe (informational): too-small limits must be rejected, none may execute"
for n in 100000 340000 360000; do
  if bk execute --bunker "$BUNKER_ADDR" --withdrawer withdrawer.keypair.json --oneshot --yes \
    --loaded-accounts-data-size "$n" >"$T/probe.txt" 2>&1; then echo "limit $n: ACCEPTED (executed!)"; echo "FAIL: probe executed" >&2; exit 1
  else echo "limit $n: rejected: $(grep -m1 -E '^error' "$T/probe.txt")"; fi
done
echo "-- executor: no Falcon secret keys on this machine, only the collected signatures (and the withdraw key)"
step ExecuteWithSigs2 execute --bunker "$BUNKER_ADDR" --withdrawer withdrawer.keypair.json --oneshot --yes
[ "$(sol balance "$RECIPIENT" --lamports | awk '{print $1}')" = 20000000 ] || { echo "FAIL: recipient balance (oneshot)" >&2; exit 1; }
echo "recipient received another 0.01 SOL"

say "7. migrate-custodian to a second bunker (trust gate: initializer path, I created it)"
step Init2,AddKey2_0,AddKey2_1,AddKey2_2,Finalize2 init --threshold 2 --key k0.falcon.pub --key k1.falcon.pub --key k2.falcon.pub
BUNKER2=$(grep '^bunker address:' "$T/out.txt" | awk '{print $3}')
echo "second bunker: $BUNKER2"
step ProposeMigrate propose --bunker "$BUNKER_ADDR" --key k0.falcon migrate-custodian --stake "$STAKE" --new-custodian "$BUNKER2"
step ApproveMigrate approve --bunker "$BUNKER_ADDR" --key k2.falcon --yes
step ExecuteMigrate execute --bunker "$BUNKER_ADDR"
CUST=$(sol stake-account "$STAKE" | awk '/Custodian/ {print $3}')
[ "$CUST" = "$BUNKER2" ] || { echo "FAIL: custodian is $CUST, expected $BUNKER2" >&2; exit 1; }
echo "stake custodian is now $BUNKER2"

say "8. transactions (explorer links, CU, size)"
printf '%-18s %-9s %7s %6s  %s\n' label version CU bytes link
while IFS=$'\t' read -r label sig; do
  st=$(python3 "$HERE/devnet_tx.py" stats "$sig")
  printf '%-18s %-9s %7s %6s  %s\n' "$label" "$(echo "$st" | python3 -c 'import json,sys;print(json.load(sys.stdin)["version"])')" \
    "$(echo "$st" | python3 -c 'import json,sys;print(json.load(sys.stdin)["cu"])')" \
    "$(echo "$st" | python3 -c 'import json,sys;print(json.load(sys.stdin)["size"])')" "$(link "$sig")"
done < "$TXS"
echo; echo "DEMO OK (workdir with throwaway keys: $T)"
