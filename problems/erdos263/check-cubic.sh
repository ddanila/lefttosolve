#!/usr/bin/env bash
# Exact searches and elliptic checks. Requires GP 2.17, C++17 and Python 3.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
gp_check() {
  "${GP:-gp}" -fq -s 256M --default breakloop=0 --default recover=0 "$1" </dev/null 2>"$tmp/errors" ||
    { cat "$tmp/errors" >&2; return 1; }
  if test -s "$tmp/errors"; then cat "$tmp/errors" >&2; return 1; fi
}
python3 -m unittest test_cubic_prime test_cubic_sieve test_origin_scale
python3 cubic_monic.py
gp_check cubic_monic.gp > "$tmp/curves"
cat "$tmp/curves"
test "$(wc -l < "$tmp/curves")" -eq 6
"${CXX:-g++}" -std=c++17 -Wall -Wextra -O2 cubic_box.cpp -o "$tmp/box"
for n in 20 50 ${CUBIC_EXTRA_BOUND:-}; do
  "$tmp/box" "$n" > "$tmp/rows"
  BOX="$tmp/rows" gp_check cubic_field.gp > "$tmp/fields"
  python3 cubic_sieve.py "$tmp/fields" "$tmp/witness" "$n"
  if [[ $n == 100 ]]; then GP="${GP:-gp}" python3 nonmonic.py --crosscheck "$tmp/fields"; fi
done
python3 branch_sieve.py "$tmp/fields"
python3 - "$tmp/fields" > "$tmp/branches" <<'PY'
import json
import sys
with open(sys.argv[1]) as rows:
    for line in rows:
        if line.startswith('[['):
            row, level = json.loads(line)
            if level:
                print(row)
PY
BRANCHES="$tmp/branches" gp_check branch_depth.gp
