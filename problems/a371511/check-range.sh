#!/usr/bin/env bash
# Run from the repository root with the prebuilt project toolchain.
set -euo pipefail
cache=${LTS_LEAN_CACHE:-$HOME/.cache/lefttosolve-lean}
export PATH="$cache/lean-4.33.1-linux/bin:$PATH" LEAN_NUM_THREADS=3
m="$cache/mathlib"
src=.oma/upstream-lint/statements/oeis-a371511.lean
test "$(git hash-object "$src")" = f3453337c8143f59f1c1e90eab590c3e1ab941ba
d=$(mktemp -d .oma/digit.XXXXXXXX)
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
build_module "$src" OMAStatements/S_oeis_a371511
build_module reductions/oeis-a371511.R1.lean OMAReductions/R_oeis_a371511_R1
build_module proofs/oeis-a371511.R1.H1.lean ArithmeticBound
build_module problems/a371511/Sieve.lean Sieve
scripts/capped.sh lean -j3 -DautoImplicit=false problems/a371511/Uniform.lean
if [[ ${1:-} == --sieve ]]; then exit 0; fi
# Expose the local lemmas in a temporary module without changing the filed reduction.
sed 's/^private //' reductions/oeis-a371511.R1.H2.R1.lean > "$d/prefix.lean"
build_module "$d/prefix.lean" DigitPrefix
build_module problems/a371511/Certificates.lean Certificates
scripts/capped.sh lean -j3 -DautoImplicit=false problems/a371511/Range.lean
