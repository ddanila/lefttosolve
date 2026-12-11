#!/usr/bin/env bash
# Run under scripts/capped.sh with Lean and the Mathlib imports available.
set -euo pipefail

build_dir=$(realpath "${1:?usage: check_modules.sh BUILD_DIRECTORY}")
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS=1
cd "$build_dir"

for module in ModEight BoxCoverage Replay FourPrimeGroup[0-9][0-9][0-9][0-9].lean; do
    module=${module%.lean}
    if [[ ! -s "$module.olean" ]]; then
        echo "Checking $module.lean"
        lean -j1 -M 7000 -o "$module.olean.tmp" "$module.lean"
        mv "$module.olean.tmp" "$module.olean"
    fi
done
lean -j1 -M 7000 FourPrime.lean
