#!/usr/bin/env bash
# Optional argument sets the maximum prime for the slower Python replay.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 -m unittest test_moving_order
g++ -std=c++17 -Wall -Wextra -O3 path_fields.cpp -o "$tmp/fields"
python3 frobenius_paths.py "$tmp/fields" "${1:-31}"
