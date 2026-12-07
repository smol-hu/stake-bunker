#!/usr/bin/env bash
# Axiom census of the LeanBunker library, inside WSL.
# Usage (repo root, Windows): scripts/w bash scripts/check-axioms.sh
# Builds the LeanBunker library, then runs lean/LeanBunker/AxiomCensus.lean, which imports the
# library root and checks that every source file under lean/LeanBunker is imported, that EVERY
# declaration of every LeanBunker.* module depends only on [propext, Classical.choice,
# Quot.sound] (as `#print axioms`), and that the headline theorems (`I<n>_...`, `trace_...`)
# are exactly its `expectedHeadline` list. The LeanBunkerTest library is not checked.
# FAILS if the census reports an error, if the output mentions `sorryAx`, if any listed axiom
# is outside the three, or if a proof source uses a banned escape hatch.
# To add theorems: import the module from LeanBunker.lean and extend `expectedHeadline`.
set -euo pipefail
. "$HOME/.elan/env"
cd "$(dirname "$0")/../lean"

fail() { echo "check-axioms: FAIL: $*" >&2; exit 1; }

# Banned in the library sources (comments included: keep them out of the prose too). The
# census is the authority (it also catches `stop`, declared axioms, anything elaborated); this
# grep only names the offending line early.
if grep -rnwE 'sorry|admit|native_decide|bv_decide|maxHeartbeats|maxRecDepth' \
    --include='*.lean' LeanBunker; then
  fail "banned token in lean/LeanBunker (above)"
fi

lake build LeanBunker 2>&1 | tail -n 1
set +e
out=$(lake env lean LeanBunker/AxiomCensus.lean 2>&1)
rc=$?
set -e
echo "$out"
[ $rc -eq 0 ] || fail "census reported errors (exit $rc)"
if grep -q 'sorryAx' <<<"$out"; then fail "sorryAx found"; fi
extra=$(grep -o 'AXIOMS [^:]*: \[.*\]' <<<"$out" | sed 's/^[^[]*\[//; s/\]$//' | tr ',' '\n' \
  | sed 's/ //g' | grep -vxE '|propext|Classical\.choice|Quot\.sound' || true)
[ -z "$extra" ] || fail "axioms outside the allowed three: $(echo $extra)"
grep -q 'CENSUS PASS' <<<"$out" || fail "no CENSUS PASS line"
n=$(grep -c 'AXIOMS ' <<<"$out" || true)
echo "check-axioms: PASS ($n headline theorems, exactly the expected list)"
