#!/usr/bin/env bash
# Run from the prepared Formal Conjectures project described in README.md.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
bash "$src/check-orbit.sh"
cache="$PWD/.lake/build/erdos263-local"
mkdir -p "$cache"
project_path=$(lake env printenv LEAN_PATH)
lean_bin=$(lake env which lean)
export LEAN_PATH="$cache:$project_path"
for name in Windows Triples Sparse Charges Escape Separation; do
  "$lean_bin" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -R "$src" \
      -o "$cache/$name.olean" "$src/$name.lean" 2>&1 | tee "$cache/$name.log"
  if grep 'depends on axioms:' "$cache/$name.log" | grep -Ev '\[propext, (Classical.choice, )?Quot.sound\]$'; then
    exit 1
  fi
done
for item in Windows:5 Triples:5 Sparse:4 Charges:3 Escape:6 Separation:2; do
  log="$cache/${item%:*}.log"
  test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$log")" -eq "${item#*:}"
done
for item in Windows:simultaneous Triples:criterion Triples:deterministic Sparse:irrational \
    Charges:necessary Escape:height Escape:irrational Separation:irrational; do
  name=${item%:*}
  grep -Fxq "'${name}263.${item#*:}' depends on axioms: [propext, Classical.choice, Quot.sound]" "$cache/$name.log"
done
