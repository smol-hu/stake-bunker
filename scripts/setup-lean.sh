#!/usr/bin/env bash
# One-time Lean setup inside WSL: elan (toolchain from lean/lean-toolchain), then fetch
# and build lean-svm. Run from the repo root on Windows: scripts/w bash scripts/setup-lean.sh
# The first build is long (lean-svm checks ~1,900 theorems).
set -euo pipefail
if [ ! -x "$HOME/.elan/bin/elan" ]; then
  curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
fi
. "$HOME/.elan/env"
cd "$(dirname "$0")/../lean"
lake update
lake build
lake build lean-svm/lean-svm
