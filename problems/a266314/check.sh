#!/usr/bin/env bash
# Build the statement and the local conditional solution in isolation.
set -euo pipefail
cd "$(dirname "$0")/../.."
cache="${XDG_CACHE_HOME:-$HOME/.cache}/lefttosolve-lean"
mathlib="$cache/mathlib"
version=$(sed -n 's|^leanprover/lean4:v||p' "$mathlib/lean-toolchain")
export PATH="$cache/lean-$version-linux/bin:$PATH" LEAN_NUM_THREADS=3
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$mathlib/.lake/build/lib/lean"
for lib in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH+=":$lib"
done

build_module() {
  local name=$1 source=$2
  mkdir -p "$work/$(dirname "$name")"
  cp "$source" "$work/$name.lean"
  scripts/capped.sh lean -j3 -DautoImplicit=false -R "$work" -o "$work/$name.olean" "$work/$name.lean"
}
build_module OMAStatements/S_oeis_a266314 .oma/upstream-lint/statements/oeis-a266314.lean
build_module PowerTargets problems/a266314/PowerTargets.lean | tee "$work/power"
scripts/capped.sh lean -j3 -DautoImplicit=false problems/a266314/Irreducible.lean | tee "$work/conditional"
for result in powerTargets admissible ofPrimeValues polynomialWitness conditional; do
  grep -Fqx "'PowerTargets.$result' depends on axioms: [propext, Classical.choice, Quot.sound]" \
    "$work/power" "$work/conditional"
done
