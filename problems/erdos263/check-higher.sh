#!/usr/bin/env bash
# Exact third and fourth backward projections. No GP needed here.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 -m unittest test_weighted
python3 scale_replay.py
python3 higher_branch.py > "$tmp/tables"
python3 branch_audit.py "$tmp/tables"
python3 branch_cover.py "$tmp/tables"
python3 -m unittest test_cancellation
python3 deep_branch.py "$tmp/tables"
python3 deep_audit.py
