#!/usr/bin/env bash
# Axiom census of the Lean proofs, inside WSL.
# Usage (repo root, Windows): scripts/w bash scripts/check-axioms.sh
# Builds the LeanBunker library, then runs lean/LeanBunker/AxiomCensus.lean, which checks every
# theorem under `LeanBunker` (collectAxioms, as `#print axioms`). FAILS if the census file errors,
# if any output mentions `sorryAx`, if any listed axiom is outside
# [propext, Classical.choice, Quot.sound], if fewer than MIN_HEADLINE headline theorems
# (`I<n>_...`, `trace_...`) were checked, or if a proof source uses a banned escape hatch.
# To add theorems: import their module in AxiomCensus.lean and raise MIN_HEADLINE.
set -euo pipefail
MIN_HEADLINE=24
. "$HOME/.elan/env"
cd "$(dirname "$0")/../lean"

fail() { echo "check-axioms: FAIL: $*" >&2; exit 1; }

# Banned in the proof sources (comments included: keep them out of the prose too).
if grep -rnwE 'sorry|admit|native_decide|bv_decide|maxHeartbeats|maxRecDepth' \
    --include='*.lean' LeanBunker; then
  fail "banned token in lean/LeanBunker (above)"
fi
if grep -rnE '^\s*axiom\s' --include='*.lean' LeanBunker; then
  fail "custom axiom in lean/LeanBunker (above)"
fi

lake build LeanBunker 2>&1 | tail -n 1
set +e
out=$(lake env lean LeanBunker/AxiomCensus.lean 2>&1)
rc=$?
set -e
echo "$out"
[ $rc -eq 0 ] || fail "census file reported errors (exit $rc)"
if grep -q 'sorryAx' <<<"$out"; then fail "sorryAx found"; fi
extra=$(grep -o 'AXIOMS [^:]*: \[.*\]' <<<"$out" | sed 's/^[^[]*\[//; s/\]$//' | tr ',' '\n' \
  | sed 's/ //g' | grep -vxE '|propext|Classical\.choice|Quot\.sound' || true)
[ -z "$extra" ] || fail "axioms outside the allowed three: $(echo $extra)"
n=$(grep -c 'AXIOMS ' <<<"$out" || true)
[ "$n" -ge "$MIN_HEADLINE" ] || fail "only $n headline theorems checked, expected >= $MIN_HEADLINE"
grep -q 'CENSUS PASS' <<<"$out" || fail "no CENSUS PASS line"
echo "check-axioms: PASS ($n headline theorems)"
