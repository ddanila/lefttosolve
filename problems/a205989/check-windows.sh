#!/usr/bin/env bash
# Run from the repository root with Lean 4.33.1 and Mathlib on LEAN_PATH.
set -euo pipefail
src=problems/a205989
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$src"/{windows.py,windows.json,generate_windows.py} "$work/"
python3 "$work/generate_windows.py"
cmp "$work/Certificates.lean" "$src/Certificates.lean"
export LEAN_PATH="$work:${LEAN_PATH:-}"
for mod in ShortCover Windows Parity Rows Certificates Bound; do
    scripts/capped.sh lean -j3 -DautoImplicit=false --root="$src" \
        -o "$work/$mod.olean" "$src/$mod.lean"
done
