#!/usr/bin/env bash
# Run a command inside WSL with the Solana/Rust toolchain on PATH.
# Build output goes to the Linux filesystem (fast) instead of /mnt/c.
# Usage from Windows Git Bash (scripts/w does exactly this, from the repo root):
#   MSYS_NO_PATHCONV=1 wsl -d Ubuntu --cd <repo path> -- bash scripts/in-wsl.sh cargo test
set -euo pipefail
. "$HOME/.cargo/env"
export PATH="$HOME/.local/share/solana/install/active_release/bin:$PATH"
export CARGO_TARGET_DIR="$HOME/cargo-target/stake-bunker"
exec "$@"
