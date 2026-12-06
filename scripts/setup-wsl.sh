#!/usr/bin/env bash
# One-time dev environment setup inside WSL2 Ubuntu.
set -euo pipefail
sudo apt-get update -qq
sudo DEBIAN_FRONTEND=noninteractive apt-get install -y -qq build-essential pkg-config libssl-dev libudev-dev clang curl git >/dev/null
if ! command -v rustup >/dev/null 2>&1 && [ ! -x "$HOME/.cargo/bin/rustup" ]; then
  curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal >/dev/null
fi
. "$HOME/.cargo/env"
if [ ! -x "$HOME/.local/share/solana/install/active_release/bin/solana" ]; then
  sh -c "$(curl -sSfL https://release.anza.xyz/stable/install)" >/dev/null
fi
grep -q 'solana/install/active_release' ~/.bashrc || echo 'export PATH=$HOME/.local/share/solana/install/active_release/bin:$PATH' >> ~/.bashrc
export PATH=$HOME/.local/share/solana/install/active_release/bin:$PATH
whoami; rustc --version; solana --version; cargo build-sbf --version
