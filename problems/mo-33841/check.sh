#!/usr/bin/env bash
# Replay the exact hypothesis at upstream revision 3b39efaa5e976cdd74cf9634ac97c4a4b02f8603.
set -euo pipefail
upstream=$(cd "${1:?Pass the upstream checkout path}" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
cap="$here/../../scripts/capped.sh"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd "$build"
export LEAN_PATH="$build:${LEAN_PATH:?Set the upstream Lean search path}"
export MIMALLOC_PURGE_DELAY=0 LEAN_NUM_THREADS=1 CAP_GB=7
lean --version | grep -F 'version 4.33.1'
mkdir OMAStatements OMAReductions

build_input() {
    local source="$upstream/$1" expected="$2" module="$3"
    test "$(git hash-object "$source")" = "$expected"
    cp "$source" "$module.lean"
    "$cap" timeout 1800 lean -o "$module.olean" "$module.lean"
}

build_input statements/mo-33841.lean \
    2e42793075e3f887116a3d1626d043e01e540012 OMAStatements/S_mo_33841
build_input reductions/mo-33841.R1.lean \
    ff68edd848886c86bb341a79da3f73acf059077e OMAReductions/R_mo_33841_R1
build_input reductions/mo-33841.R1.H1.R1.lean \
    d3541a6124ff309ebdc8f265c89194a16b443f25 OMAReductions/R_mo_33841_R1_H1_R1

cp "$here"/{Counterexample,Audit}.lean .
"$cap" timeout 1800 lean -DautoImplicit=false -o Counterexample.olean Counterexample.lean
"$cap" timeout 1800 lean -DautoImplicit=false Audit.lean | tee axioms
test "$(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' axioms)" = 9
grep -Fq "'OMA.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]" axioms
