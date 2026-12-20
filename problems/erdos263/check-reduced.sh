#!/usr/bin/env bash
# Run from the prepared Formal Conjectures project described in README.md.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cache="$PWD/.lake/build/erdos263-local"
mkdir -p "$cache"
project_path=$(lake env printenv LEAN_PATH)
lean_bin=$(lake env which lean)
export LEAN_PATH="$cache:$project_path"
for name in Backward Reduced ReducedSeries; do
  "$lean_bin" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -R "$src" \
      -o "$cache/$name.olean" "$src/$name.lean" 2>&1 | tee "$cache/$name.log"
  if grep 'depends on axioms:' "$cache/$name.log" | grep -Ev '\[propext, (Classical.choice, )?Quot.sound\]$'; then
    exit 1
  fi
done
for item in Backward:1 Reduced:8 ReducedSeries:1; do
  test "$(grep -c "depends on axioms:" "$cache/${item%:*}.log")" -eq "${item#*:}"
done
grep -Fxq "'ReducedSeries263.necessary' depends on axioms: [propext, Classical.choice, Quot.sound]" "$cache/ReducedSeries.log"
