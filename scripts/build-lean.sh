#!/usr/bin/env bash
# Compile a Lean entrypoint to sBPF with lean-svm, inside WSL.
# Usage (repo root, Windows): scripts/w bash scripts/build-lean.sh <Module> <decl> <name> [--certify] [--dump-asm]
# Output: $CARGO_TARGET_DIR/deploy/<name>.so (expanded here, inside WSL), then its sha256.
# Runs from lean/ so `lake exe` puts both this package and lean-svm on LEAN_PATH.
set -euo pipefail
if [ $# -lt 3 ]; then
  echo "usage: $0 <Module> <decl> <name> [--certify] [--dump-asm]" >&2
  exit 2
fi
mod=$1 decl=$2 name=$3
shift 3
. "$HOME/.elan/env"
: "${CARGO_TARGET_DIR:?run via scripts/w (sets CARGO_TARGET_DIR)}"
out="$CARGO_TARGET_DIR/deploy/$name.so"
mkdir -p "$(dirname "$out")"
cd "$(dirname "$0")/../lean"
lake build
lake exe lean-svm build "$mod" "$decl" -o "$out" "$@"
sha256sum "$out"
