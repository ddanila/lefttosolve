#!/usr/bin/env bash
# Build the proof files from source before checking the two research modules.
set -euo pipefail
cd "$(dirname "$0")/../.."
cache="${XDG_CACHE_HOME:-$HOME/.cache}/lefttosolve-lean"
fc=$(realpath "${OMA_FC:-.oma/upstream-lint/.oma/formal-conjectures}")
version=$(sed -n 's|^leanprover/lean4:v||p' "$fc/lean-toolchain")
export PATH="$cache/lean-$version-linux/bin:$PATH" LEAN_NUM_THREADS=3
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cap="$PWD/scripts/capped.sh"
(cd "$fc" && "$cap" lake build FormalConjectures.Wikipedia.Dickson)
paths=$(cd "$fc" && lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$paths"

build_module() {
  local name=$1 source=$2
  mkdir -p "$work/$(dirname "$name")"
  cp "$source" "$work/$name.lean"
  "$cap" lean -j3 -R "$work" -o "$work/$name.olean" "$work/$name.lean"
}
build_module OMAStatements/S_oeis_a369228 .oma/upstream-lint/statements/oeis-a369228.lean
build_module OMAReductions/R_oeis_a369228_R1 reductions/oeis-a369228.R1.lean
build_module RunCertificates proofs/oeis-a369228.R1.H1.lean
build_module Conditional problems/a369228/Conditional.lean | tee "$work/reports"
build_module Profiles problems/a369228/Profiles.lean | tee -a "$work/reports"
for result in conditional parity_words profile rankings; do
  grep -Fqx "'OmegaProfiles.$result' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/reports"
done
