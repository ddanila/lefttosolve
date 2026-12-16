#!/usr/bin/env bash
# Run from the repository root with the prebuilt project toolchain.
set -euo pipefail
cache=${LTS_LEAN_CACHE:-$HOME/.cache/lefttosolve-lean}
export PATH="$cache/lean-4.33.1-linux/bin:$PATH" LEAN_NUM_THREADS=3
m="$cache/mathlib"
src=.oma/upstream-lint/statements/oeis-a205989.lean
test "$(git hash-object "$src")" = 8acd2dd07b2dab9272c93a238ad3655c6c2162cd
d=$(mktemp -d .oma/wilson.XXXXXXXX)
trap 'rm -rf "$d"' EXIT
mkdir "$d/OMAStatements" "$d/OMAReductions"
export LEAN_PATH="$PWD/$d:$m/.lake/build/lib/lean"
for lib in "$m"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$lib"
done
build_module() {
    cp "$1" "$d/$2.lean"
    scripts/capped.sh lean -j3 -DautoImplicit=false --root="$d" -o "$d/$2.olean" "$d/$2.lean"
}
build_module "$src" OMAStatements/S_oeis_a205989
build_module reductions/oeis-a205989.R1.lean OMAReductions/R_oeis_a205989_R1
build_module proofs/oeis-a205989.R1.H1.lean LongDivision
scripts/capped.sh lean -j3 -DautoImplicit=false problems/a205989/Range.lean
