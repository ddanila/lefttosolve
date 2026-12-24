#!/usr/bin/env bash
# Use a fresh output directory to keep the curve records and witnesses.
set -euo pipefail
out=${1:-$(mktemp -d)}
mkdir -p "$out"
out=$(cd "$out" && pwd)
echo "Results in $out"
set -C
cd "$(dirname "$0")"
export GP=${GP:-gp}
gp_check() {
  "$GP" -fq -s 256M --default breakloop=0 --default recover=0 "$1" </dev/null 2>"$out/$1.err" ||
    { cat "$out/$1.err" >&2; return 1; }
  if test -s "$out/$1.err"; then cat "$out/$1.err" >&2; return 1; fi
}
python3 -m unittest test_nonmonic
gp_check nonmonic_identities.gp
python3 nonmonic.py "$out/witness.jsonl"
python3 nonmonic_sieve.py > "$out/curves"
CURVES="$out/curves" gp_check nonmonic_rank.gp > "$out/ranks.jsonl"
python3 nonmonic_sieve.py "$out/ranks.jsonl" > "$out/reductions.jsonl"
