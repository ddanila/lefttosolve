#!/usr/bin/env bash
# Run from the prepared Formal Conjectures project described in README.md.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
bash "$src/check-reduced.sh"
cache="$PWD/.lake/build/erdos263-local"
mkdir -p "$cache"
project_path=$(lake env printenv LEAN_PATH)
lean_bin=$(lake env which lean)
export LEAN_PATH="$cache:$project_path"
for name in Cumulative Orbit Quadratic PolynomialTail Rate Tracking Branch Compatibility; do
  "$lean_bin" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -R "$src" \
      -o "$cache/$name.olean" "$src/$name.lean" 2>&1 | tee "$cache/$name.log"
  if grep 'depends on axioms:' "$cache/$name.log" | grep -Ev '\[propext, (Classical.choice, )?Quot.sound\]$'; then
    exit 1
  fi
done
for item in Cumulative:2 Orbit:3 Quadratic:1 PolynomialTail:2 Rate:1 Tracking:3 Branch:2 Compatibility:1; do
  test "$(grep -c "depends on axioms:" "$cache/${item%:*}.log")" -eq "${item#*:}"
done
grep -Fxq "'Rate263.smooth' depends on axioms: [propext, Classical.choice, Quot.sound]" "$cache/Rate.log"
grep -Fxq "'Compatibility263.criterion' depends on axioms: [propext, Classical.choice, Quot.sound]" "$cache/Compatibility.log"
