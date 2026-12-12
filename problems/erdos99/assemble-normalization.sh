#!/usr/bin/env bash
# Emit the original normalization proof for local regression checks only.
# H2 already contains checkedStress. Scope each file's open declarations.
set -euo pipefail
cd "$(dirname "$0")/../.."
parent='Erdos99.erdos_99.R3.H2.R2.H2.R1.H1.R1.H1'
step="${parent}.R1"
ns="OMA.R_${step//./_}"
sed '/^open Filter/i section' "reductions/$step.lean"
echo end
include_child() {
    echo section
    sed "/^import /d;s/^theorem OMA\.solution/theorem Erdos99Local.$2/" "proofs/$step.$1.lean"
    echo end
}
include_child H2 checkedDetection
include_child H3 checkedPath
echo "theorem OMA.solution : ${ns%_H1_R1}.H1 := $ns.main Erdos99Local.checkedStress Erdos99Local.checkedDetection Erdos99Local.checkedPath"
