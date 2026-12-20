#!/usr/bin/env bash
# Run in a Lake project containing the merged Erdős 263(i) R4.H1.R1 module.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cache="$PWD/.lake/build/erdos263-local"
mkdir -p "$cache"
project_path=$(lake env printenv LEAN_PATH)
lean_bin=$(lake env which lean)
export LEAN_PATH="$cache:$project_path"
for name in Crossing Series Scale TwoLines; do
  "$lean_bin" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -R "$src" \
      -o "$cache/$name.olean" "$src/$name.lean" 2>&1 | tee "$cache/$name.log"
  if grep 'depends on axioms:' "$cache/$name.log" | grep -Fv '[propext, Classical.choice, Quot.sound]'; then
    echo "Unexpected axioms in $name" >&2
    exit 1
  fi
done
grep -Fxq "'LogSeries263.irrational' depends on axioms: [propext, Classical.choice, Quot.sound]" "$cache/Series.log"
grep -Fxq "'TailCrossing.prefixBound' depends on axioms: [propext, Classical.choice, Quot.sound]" "$cache/TwoLines.log"
