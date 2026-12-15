#!/usr/bin/env bash
# Run from the repository root with the usual cached mathlib and upstream checkout.
set -euo pipefail
cache=${LEAN_CACHE:-"$HOME/.cache/lefttosolve-lean"}
upstream=${OMA_UPSTREAM:-.oma/upstream-lint}
version=$(sed 's/^leanprover\/lean4:v//' "$cache/mathlib/lean-toolchain")
export PATH="$cache/lean-$version-linux/bin:$PATH"
mkdir -p .oma
work=$(mktemp -d .oma/a269363.XXXXXX)
trap 'rm -rf "$work"' EXIT
mkdir "$work/OMAStatements" "$work/OMAReductions"
cp "$upstream/statements/oeis-a269363.lean" "$work/OMAStatements/S_oeis_a269363.lean"
cp "$upstream/reductions/oeis-a269363.R2.lean" "$work/OMAReductions/R_oeis_a269363_R2.lean"
cp reductions/oeis-a269363.R2.H1.R1.lean "$work/OMAReductions/R_oeis_a269363_R2_H1_R1.lean"
cp proofs/oeis-a269363.R2.H1.R1.H1.lean "$work/Neighbor.lean"
export LEAN_PATH="$PWD/$work:$cache/mathlib/.lake/build/lib/lean"
for lib in "$cache"/mathlib/.lake/packages/*/.lake/build/lib/lean; do
    export LEAN_PATH="$LEAN_PATH:$lib"
done
for module in OMAStatements/S_oeis_a269363 OMAReductions/R_oeis_a269363_R2 \
              OMAReductions/R_oeis_a269363_R2_H1_R1 Neighbor; do
    scripts/capped.sh lean -j3 --root="$work" -o "$work/$module.olean" "$work/$module.lean"
done
scripts/capped.sh lean -j3 -DautoImplicit=false problems/a269363/Descent.lean | tee "$work/audit"
PYTHONPATH=scripts python3 - "$work/audit" <<'PY'
from check import audit
from pathlib import Path
import sys
audit(Path(sys.argv[1]).read_text(), ['A269363.' + name for name in
      ('connected', 'mersenne', 'three_above', 'below_power')])
PY
g++ -std=c++17 -O3 -Wall -Wextra problems/a269363/descent.cpp -o "$work/scan"
scripts/capped.sh "$work/scan"

scripts/capped.sh lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false problems/a269363/Carry.lean | tee "$work/carry-audit"
PYTHONPATH=scripts python3 - "$work/carry-audit" <<'PYTHON'
from check import audit
from pathlib import Path
import sys
audit(Path(sys.argv[1]).read_text(), ['A269363.Carry.' + name for name in
      ('quotient', 'connected', 'gap', 'edge')])
PYTHON
g++ -std=c++17 -O3 -Wall -Wextra -pedantic problems/a269363/carries.cpp -o "$work/carries"
scripts/capped.sh "$work/carries" "${CARRY_LIMIT:-262144}"
