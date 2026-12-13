#!/usr/bin/env bash
# From the repository root, using the cached mathlib and upstream statements.
set -euo pipefail
cache=${LEAN_CACHE:-"$HOME/.cache/lefttosolve-lean"}
upstream=${OMA_UPSTREAM:-.oma/upstream-lint}
version=$(sed 's/^leanprover\/lean4:v//' "$cache/mathlib/lean-toolchain")
export PATH="$cache/lean-$version-linux/bin:$PATH"
mkdir -p .oma
work=$(mktemp -d .oma/a386311.XXXXXX)
trap 'rm -rf "$work"' EXIT
mkdir "$work/OMAStatements"
export LEAN_PATH="$PWD/$work:$cache/mathlib/.lake/build/lib/lean"
for lib in "$cache"/mathlib/.lake/packages/*/.lake/build/lib/lean; do
    export LEAN_PATH="$LEAN_PATH:$lib"
done
for id in 386311 352743; do
    module="$work/OMAStatements/S_oeis_a$id"
    cp "$upstream/statements/oeis-a$id.lean" "$module.lean"
    scripts/capped.sh lean -j3 --root="$work" -o "$module.olean" "$module.lean"
done
scripts/capped.sh lean -j3 -DautoImplicit=false problems/a386311/FirstFailure.lean | tee "$work/audit"
PYTHONPATH=scripts python3 - "$work/audit" <<'PY'
from check import audit
from pathlib import Path
import sys
audit(Path(sys.argv[1]).read_text(), ['FirstFailure.' + name for name in
      ('candidates', 'equivalent', 'prefixes', 'largest', 'criterion')])
PY
