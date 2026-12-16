#!/usr/bin/env bash
# Run from the repository root with the prebuilt project toolchain.
set -euo pipefail
cache=${LTS_LEAN_CACHE:-$HOME/.cache/lefttosolve-lean}
export PATH="$cache/lean-4.33.1-linux/bin:$PATH" LEAN_NUM_THREADS=3
m="$cache/mathlib"
src=.oma/upstream-lint/statements/oeis-a278919.lean
test "$(git hash-object "$src")" = 2d4f2c639abd6634ea866056d97945cbc4b833ba
d=$(mktemp -d .oma/powers.XXXXXXXX)
trap 'rm -rf "$d"' EXIT
mkdir "$d/OMAStatements"
export LEAN_PATH="$PWD/$d:$m/.lake/build/lib/lean"
for lib in "$m"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$lib"
done
module="$d/OMAStatements/S_oeis_a278919"
cp "$src" "$module.lean"
scripts/capped.sh lean -j3 -DautoImplicit=false --root="$d" -o "$module.olean" "$module.lean"
cp problems/a278919/Powers.lean "$d/PowerProof.lean"
scripts/capped.sh lean -j3 -DautoImplicit=false --root="$d" -o "$d/PowerProof.olean" "$d/PowerProof.lean"
scripts/capped.sh lean -j3 -DautoImplicit=false problems/a278919/Repunits.lean
scripts/capped.sh lean -j3 -DautoImplicit=false problems/a278919/Parity.lean
