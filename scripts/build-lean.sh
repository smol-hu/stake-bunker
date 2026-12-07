#!/usr/bin/env bash
# Compile a Lean entrypoint to sBPF with lean-svm, inside WSL.
# Usage (repo root, Windows): scripts/w bash scripts/build-lean.sh <Module> <decl> <name> [--certify] [--dump-asm]
# Output: $CARGO_TARGET_DIR/deploy/<name>.so (default target dir: <repo>/target, as for cargo),
# then its sha256.
# Runs from lean/ so `lake exe` puts both this package and lean-svm on LEAN_PATH.
set -euo pipefail
if [ $# -lt 3 ]; then
  echo "usage: $0 <Module> <decl> <name> [--certify] [--dump-asm]" >&2
  exit 2
fi
mod=$1 decl=$2 name=$3
shift 3
. "$HOME/.elan/env"
repo=$(cd "$(dirname "$0")/.." && pwd)
# Same default as cargo: <repo>/target. A relative CARGO_TARGET_DIR is taken from the current
# directory, made absolute here because the build runs from lean/.
target=${CARGO_TARGET_DIR:-$repo/target}
case "$target" in /*) ;; *) target="$PWD/$target" ;; esac
out="$target/deploy/$name.so"
mkdir -p "$(dirname "$out")"
cd "$repo/lean"
lake build
lake exe lean-svm build "$mod" "$decl" -o "$out" "$@"
sha256sum "$out"
