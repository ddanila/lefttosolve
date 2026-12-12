#!/usr/bin/env bash
# Run from any directory. The active lake environment must provide the pinned Mathlib.
set -euo pipefail
repo=$(cd "$(dirname "$0")/../.." && pwd)
cd "$repo"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/OMAStatements" "$tmp/OMAReductions"
rev=e123e2b36501ac044cc3c7a538c70b62c26bad82
download() {
    local path=$1 sha=$2 dest=$3
    curl -fsSL --max-time 45 "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/$rev/$path" -o "$dest"
    test "$(git hash-object "$dest")" = "$sha" || { echo "Wrong blob for $path" >&2; exit 1; }
}
download statements/mo-206188.lean 3934463329b652ff215b3da5a2c24cbcdd677020 "$tmp/OMAStatements/S_mo_206188.lean"
download reductions/mo-206188.R2.lean dfed71ebd553c15d12abd8b3c909c49c14b9d030 "$tmp/OMAReductions/R_mo_206188_R2.lean"
download reductions/mo-206188.R2.H2.R1.lean 986b7e9475bb0fb5d40b66f33109c2ebe8aa9890 "$tmp/OMAReductions/R_mo_206188_R2_H2_R1.lean"
download proofs/mo-206188.R2.H1.lean 0436d7bede5107061cd6f274c69436dc27c2dfc6 "$tmp/normal.lean"
download proofs/mo-206188.R2.H2.R1.H1.lean 127025238c7adc6c2bacc10049a838c2f0c1fe49 "$tmp/abelian.lean"
node=mo-206188.R2.H2.R1.H2.R1
cp "reductions/$node.lean" "$tmp/OMAReductions/R_mo_206188_R2_H2_R1_H2_R1.lean"
# The platform builds each proof separately with the same declaration name.
# Rename the three entry points so all can coexist in one environment.
{
    echo 'import OMAReductions.R_mo_206188_R2_H2_R1_H2_R1'
    sed '/^import /d;s/theorem OMA.solution/theorem OMA.normalCase/' "$tmp/normal.lean"
    sed '/^import /d;s/theorem OMA.solution/theorem OMA.abelianCase/' "$tmp/abelian.lean"
    sed '/^import /d;s/theorem OMA.solution/theorem OMA.indexCase/' "proofs/$node.H1.lean"
    sed '/^import /d' "reductions/$node.H2.R1.lean"
} > "$tmp/Branches.lean"
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
for mod in OMAStatements/S_mo_206188 OMAReductions/R_mo_206188_R2 \
    OMAReductions/R_mo_206188_R2_H2_R1 OMAReductions/R_mo_206188_R2_H2_R1_H2_R1 Branches; do
    scripts/capped.sh lean -j3 -R "$tmp" -o "$tmp/$mod.olean" "$tmp/$mod.lean"
done
scripts/capped.sh lean -j3 -DautoImplicit=false problems/mo-206188/Conditional.lean | tee "$tmp/report"
grep -Fxq "'RelativeGeneration.conditional' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/report"
