#!/usr/bin/env bash
# Run from the repository root with a cached formal-conjectures checkout.
# The optional second argument is a directory of local source files.
set -euo pipefail
fc=$(realpath "${1:?pass the formal-conjectures checkout}")
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
top="$PWD"
local_sources=""
if [[ $# -ge 2 ]]; then
    local_sources=$(realpath "$2")
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
mkdir OMAStatements OMAReductions
fetch_source() {
    local relative=$1 expected=$2 remote=$3
    if [[ -n $local_sources ]]; then
        cp "$local_sources/$relative.lean" "$relative.lean"
    else
        curl --fail --silent --show-error --max-time 60 \
            "https://raw.githubusercontent.com/$remote.lean" -o "$relative.lean"
    fi
    if [[ $(git hash-object "$relative.lean") != "$expected" ]]; then
        echo "Unexpected source bytes in $relative.lean" >&2
        exit 1
    fi
}
upstream=lefttosolve2/open-math-agents/9c2cbb4976ae7e60db187e61921947d56af50a17
article=sarveshkapre/discoveries/0e762e385eaad67d36c4d761d1939aa35398a6d7
article+=/collaborations/sunidhiashtekar/manuscripts/prime-generators
fetch_source OMAStatements/S_oeis_a382261 0d1a9a5e22ae7d3892d2f017909151d181312587 \
    "$upstream/statements/oeis-a382261"
fetch_source OMAReductions/R_oeis_a382261_R1 555f7ffcb835e9d484714ca2440eea26788ca121 \
    "$upstream/reductions/oeis-a382261.R1"
fetch_source Seed c57e09cdcea84f2fa4495bffd2cbcffb18cd42a9 "$upstream/proofs/oeis-a382261.R1.H1"
fetch_source Expansion 21cd8e1408f9964a9ad5d7f06e972ec1134c6015 "$article/Expansion"
fetch_source Exponents b42977b5cdb3a510d7045400185fe670d29aa45a "$article/Exponents"
cp "$top/problems/a382261/Audit.lean" .
lean_bin=$(cd "$fc" && lake env which lean)
raw_path=$(cd "$fc" && lake env printenv LEAN_PATH)
LEAN_PATH=$work
IFS=: read -ra entries <<< "$raw_path"
for entry in "${entries[@]}"; do
    if [[ $entry = /* ]]; then
        LEAN_PATH+=":$entry"
    elif [[ -n $entry ]]; then
        LEAN_PATH+=":$fc/$entry"
    fi
done
export LEAN_PATH MIMALLOC_PURGE_DELAY=0 LEAN_NUM_THREADS=1
"$lean_bin" --version | grep -F 'version 4.33.1,'
for module in OMAStatements/S_oeis_a382261 OMAReductions/R_oeis_a382261_R1 \
              Seed Expansion Exponents Audit; do
    "$top/scripts/capped.sh" timeout 1800 "$lean_bin" -o "$module.olean" "$module.lean" | tee "$module.log"
done
for decl in sample_eq_pi_difference check_exponent GoldenExpansion.expansion_of_matomaki \
            h2_check OMA.solution root_check band_exponents; do
    grep -Fxq "'$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" Audit.log
done
echo 'Verified all seven axiom reports. H2 and the root require Matomaki10.'
