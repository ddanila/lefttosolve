#!/usr/bin/env bash
# Run from the pinned Mathlib Lake project with Lean 4.33.1 on PATH.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
mkdir "$build/PrimeResearch"
export LEAN_NUM_THREADS=3
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
cd "$build"
for name in Barrier Epoch Opening; do
  cp "$src/$name.lean" PrimeResearch/
  "$src/../../scripts/capped.sh" lean -DwarningAsError=true \
    -o "PrimeResearch/$name.olean" "PrimeResearch/$name.lean"
done
