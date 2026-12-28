#!/usr/bin/env bash
# Generate and verify the whole four-prime theorem in one Lean file.
set -euo pipefail
cd "$(dirname "$0")/../.."
cache=${LTS_LEAN_CACHE:-$HOME/.cache/lefttosolve-lean}
export PATH="$cache/lean-4.33.1-linux/bin:$PATH" LEAN_NUM_THREADS=3
m="$cache/mathlib"
export LEAN_PATH="$m/.lake/build/lib/lean"
for lib in "$m"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$lib"
done
mkdir -p .oma
d=$(mktemp -d .oma/four.XXXXXXXX)
trap 'rm -rf "$d"' EXIT
p=problems/mo-315770
scripts/capped.sh python3 "$p/generate_four.py" >"$d/FourPrime.lean"
test "$(wc -c <"$d/FourPrime.lean")" -le "$((1850 * 1024))"
MIMALLOC_PURGE_DELAY=0 scripts/capped.sh lean -j2 -DautoImplicit=false \
    -DrelaxedAutoImplicit=false "$d/FourPrime.lean"
