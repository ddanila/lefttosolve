#!/usr/bin/env bash
# Run with Lean 4.33.1 on PATH and LEAN_PATH set for the Left to Solve checkout.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
src=${1:?pass the Formal Conjectures root containing FormalConjecturesUtil}
src=$(cd "$src" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export MIMALLOC_PURGE_DELAY=0 LEAN_NUM_THREADS=1 CAP_GB=7
export LEAN_PATH="$work:${LEAN_PATH:?use the Lean environment with Mathlib and FormalConjecturesUtil}"
check() {
    printf '%s  %s\n' "$2" "$1" | sha256sum --check
}
fetch() {
    curl -fsSL --max-time 60 --compressed "$1" -o "$2"
    check "$2" "$3"
}
run_lean() {
    "$root/scripts/capped.sh" timeout 1800 lean "$@"
}
lean --version | grep 'version 4[.]33[.]1,\|version 4[.]33[.]1 '
cd "$work"
task=fc-v2-variants-sq-53b6bb175114c33642dffc54-counterexample
validator=https://raw.githubusercontent.com/conjectures-io/conjectures-validator/122006919778163895802615208441b9333bbdd9
tasks=https://raw.githubusercontent.com/conjectures-io/conjectures-tasks/f5dab9b843c460bf946e0ec7b0e6ad2f2f739eb8
oma=https://raw.githubusercontent.com/lefttosolve2/open-math-agents/3126a2ce26ce431c33290f3ba02a391f543617d8

fetch "$validator/lean/DependencyClosure.lean" DependencyClosure.lean \
    8f1a26261b85cf6b46018fa5ad832cf51a0edf5581e4ed0685c157a1791ee505
fetch "$tasks/versions/$task/task-version.json" task-version.json \
    10ff0f6a766f0ebb1cb165f3537176a41b23a15990a19a30e76d01c9a98d4f09
fetch "$tasks/versions/$task/Challenge.lean" Challenge.lean \
    e2254e42c9739601f1171284aab3a1cf0f1af1c7a04b172bb1ef6e4303008239
fetch "$tasks/task-versions.json" registry.json \
    b05b7c4375bb28927dbf752e8d15ca2a05b808c0cf9393b372633b6fd066cf69
fetch "$oma/reductions/Erdos789.erdos_789.variants.sq.R2.lean" R2.lean \
    dbf37b2e849dc437581d4e8d891be87649d54fc883720cef0a4921c1bb403b4e
source_path=FormalConjectures/ErdosProblems/789.lean
mkdir -p FormalConjectures/ErdosProblems
cp "$src/$source_path" "$source_path"
check "$source_path" 832e0544610a12a63e3b03a724a42bca6e3fcc0f3073f20af99d686abf15eda8
python3 - "$task" "$here/Implication.lean" "$source_path" <<'PY'
from pathlib import Path
import json
import sys

task_id, proof, source = sys.argv[1:]
task = json.loads(Path("task-version.json").read_bytes())
rows = json.loads(Path("registry.json").read_bytes())["versions"]
entry, = (r for r in rows if r["task_id"] == task_id)
for key in ("dependency_identity_sha256", "environment_identity_sha256"):
    if entry[key] != task[key]:
        raise ValueError(f"{key} mismatch")
target = "Erdos789.erdos_789.variants.sq"
if entry["mode"] != "counterexample" or entry["theorems"] != [target]:
    raise ValueError("unexpected task")
if not any(r["repository_commit"] == "6adcbe13652f4e7c69ad02a783465ae2a99d5cb3"
           for r in entry["admissions"]):
    raise ValueError("missing catalog")
if f'theorem target : ¬ (fcTypeOfName% "{target}")' not in Path("Challenge.lean").read_text():
    raise ValueError("unexpected polarity")
local = Path(proof).read_text()
if "\n".join(Path(source).read_text().splitlines()[55:63]) not in local:
    raise ValueError("threshold definitions differ")
if "\n".join(Path("R2.lean").read_text().splitlines()[24:27]) not in local:
    raise ValueError("H2 differs")
PY
run_lean "$source_path" -o "${source_path%.lean}.olean" >source.log || {
    cat source.log
    exit 1
}
run_lean DependencyClosure.lean -o DependencyClosure.olean
run_lean "$here/Extract.lean" >closure.json || {
    cat closure.json
    exit 1
}
python3 "$root/scripts/compare_declarations.py" task-version.json closure.json
run_lean "$here/Implication.lean" | tee comparison.log
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' comparison.log)" = 2
