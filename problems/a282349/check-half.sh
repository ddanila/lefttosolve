#!/usr/bin/env bash
# Run from the repository root with Lean 4.33.1 and Mathlib on LEAN_PATH.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
{
    echo 'import Mathlib'
    sed -n '/^namespace OMA.S_oeis_a282349/,/^def octahedral/p' \
        "${1:-.oma/upstream-lint/statements/oeis-a282349.lean}"
    echo 'end OMA.S_oeis_a282349'
    sed -n '4,/^namespace OctahedralPairs/{ /^namespace OctahedralPairs/!p; }' \
        proofs/oeis-a282349.R1.H2.R1.H2.R1.H1.lean
    cat problems/a282349/Half.inc
} >"$work/Half.lean"
scripts/capped.sh lean -j2 -DautoImplicit=false "$work/Half.lean"
