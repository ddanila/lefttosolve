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
task=fc-v2-erdos322-erdos-322-d3dced615017559da95fbec3-counterexample
validator=https://raw.githubusercontent.com/conjectures-io/conjectures-validator/122006919778163895802615208441b9333bbdd9
tasks=https://raw.githubusercontent.com/conjectures-io/conjectures-tasks/f5dab9b843c460bf946e0ec7b0e6ad2f2f739eb8
oma=https://raw.githubusercontent.com/lefttosolve2/open-math-agents/32b255efc9dd42a01ff85c5f572520c02be57d6c

fetch "$validator/lean/DependencyClosure.lean" DependencyClosure.lean \
    8f1a26261b85cf6b46018fa5ad832cf51a0edf5581e4ed0685c157a1791ee505
fetch "$tasks/versions/$task/task-version.json" task-version.json \
    eef229e2b65dbf4751127e508d6ab463062e5dec2f641207df2783aad1bf9689
fetch "$tasks/versions/$task/Challenge.lean" Challenge.lean \
    338397dc0b4e5c036456648d504ab06f2f1e2e4078e8c3e617a18197491b5860
fetch "$tasks/task-versions.json" registry.json \
    b05b7c4375bb28927dbf752e8d15ca2a05b808c0cf9393b372633b6fd066cf69
source_path=FormalConjectures/ErdosProblems/322.lean
mkdir -p FormalConjectures/ErdosProblems
cp "$src/$source_path" "$source_path"
check "$source_path" eb7acc4eb5880cea555518c143ce4e7a687b70d6c380f17b11912baab17dd989
python3 - "$task" "$here/Comparison.lean" "$source_path" <<'PY'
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
target = "Erdos322.erdos_322"
if entry["mode"] != "counterexample" or entry["theorems"] != [target]:
    raise ValueError("unexpected task")
if not any(r["repository_commit"] == "6adcbe13652f4e7c69ad02a783465ae2a99d5cb3"
           for r in entry["admissions"]):
    raise ValueError("missing catalog")
if f'theorem target : ¬ (fcTypeOfName% "{target}")' not in Path("Challenge.lean").read_text():
    raise ValueError("unexpected polarity")
local = Path(proof).read_text()
if " ".join(Path(source).read_text().split("theorem erdos_322 :")[1]
            .split(":= by")[0].split()) not in " ".join(local.split()):
    raise ValueError("theorem statement mismatch")
PY
mkdir -p OMAReductions Proofs
while read -r hash path; do
    fetch "$oma/$path" "${path##*/}" "$hash"
done < "$here/upstream.sha256"
test "$(wc -l < "$here/upstream.sha256")" -eq 17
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

# The eight original proof headers all declare OMA.solution. Give those
# declarations distinct names so the modules can be imported together.
for a in R1 R2 R2.H2.R1 R3 R3.H1.R1 R1.H2.R1 R1.H2.R1.H2.R1 R1.H2.R2 R1.H2.R3 \
    R1.H1 R1.H2.R1.H1 R1.H2.R1.H2.R1.H1 R1.H2.R2.H1 R2.H1 R2.H2.R1.H1 R3.H1.R1.H2 R3.H2; do
    id="Erdos322.erdos_322.$a"
    if [[ $id == *.R? ]]; then
        path="OMAReductions/R_${id//./_}"
        cp "$id.lean" "$path.lean"
    else
        path="Proofs/${a//./_}"
        test "$(grep -c 'theorem OMA.solution :' "$id.lean")" = 1
        sed "s/theorem OMA.solution :/theorem Bridge.${a//./_} :/" "$id.lean" > "$path.lean"
    fi
    run_lean "$path.lean" -o "$path.olean"
done
run_lean "$here/Comparison.lean" | tee comparison.log
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' comparison.log)" = 5
