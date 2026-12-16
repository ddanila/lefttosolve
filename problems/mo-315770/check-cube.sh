#!/usr/bin/env bash
# Run from the repository root with the prebuilt project toolchain.
set -euo pipefail
cache=${LTS_LEAN_CACHE:-$HOME/.cache/lefttosolve-lean}
export PATH="$cache/lean-4.33.1-linux/bin:$PATH" LEAN_NUM_THREADS=3
m="$cache/mathlib"
src=.oma/upstream-lint/statements/mo-315770.lean
test "$(git hash-object "$src")" = 332363e16b6ce482be7f1321768c14b3383dd1c3
d=$(mktemp -d .oma/cube.XXXXXXXX)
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
build_module "$src" OMAStatements/S_mo_315770
if [[ ${1:-} == --two-primes ]]; then
    test "$(git hash-object .oma/upstream-lint/reductions/mo-315770.R1.lean)" = 399a51c853d7819536f1ec94795eaed404961286
    build_module .oma/upstream-lint/reductions/mo-315770.R1.lean OMAReductions/R_mo_315770_R1
    build_module reductions/mo-315770.R1.H2.R3.lean OMAReductions/R_mo_315770_R1_H2_R3
    build_module proofs/mo-315770.R1.H2.R3.H1.lean RectangleProof
    scripts/capped.sh lean -j3 -DautoImplicit=false problems/mo-315770/TwoPrimeSum.lean
    exit 0
fi
build_module reductions/mo-315770.R3.lean OMAReductions/R_mo_315770_R3
if [[ ${1:-} == --fourth || ${1:-} == --windows ]]; then
    build_module reductions/mo-315770.R3.H2.R1.lean OMAReductions/R_mo_315770_R3_H2_R1
    target=Fourth
    if [[ $1 == --windows ]]; then target=Windows; fi
    scripts/capped.sh lean -j3 -DautoImplicit=false "problems/mo-315770/$target.lean"
    exit 0
fi
build_module proofs/mo-315770.R3.H1.lean CubeIdentity
scripts/capped.sh lean -j3 -DautoImplicit=false problems/mo-315770/Cube.lean
