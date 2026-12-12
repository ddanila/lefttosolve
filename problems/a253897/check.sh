#!/usr/bin/env bash
# Build the two statements, the reduction and its H1 certificate in isolation.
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
  scripts/capped.sh lean -j3 -R "$work" -o "$work/$name.olean" "$work/$name.lean"
}
for id in a253897 a252984; do
  build_module "OMAStatements/S_oeis_$id" ".oma/upstream-lint/statements/oeis-$id.lean"
done
build_module OMAReductions/R_oeis_a253897_R1 reductions/oeis-a253897.R1.lean
build_module Certificate proofs/oeis-a253897.R1.H1.lean
scripts/capped.sh lean -j3 -DautoImplicit=false problems/a253897/Common.lean | tee "$work/report"
for result in equivalent tail; do
  grep -Fqx "'CommonRestart.$result' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/report"
done
