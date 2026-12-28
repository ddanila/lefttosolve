#!/usr/bin/env bash
# Run a command under a hard memory cap, and refuse to start it when the machine is short of memory.
#
#   scripts/capped.sh lake env lean proofs/oeis-a000000.lean      # 7 GiB, the platform checker's limit
#   CAP_GB=16 scripts/capped.sh ./check_boundary_layers 2876      # exploration or unchanged upstream dependency prebuilds
#
# The cap kills only this command when it grows too large, instead of letting the kernel pick a victim
# among the watchers and the session. See "While proving" in GOAL.md.
set -euo pipefail
cap=${CAP_GB:-7}
reserve=${RESERVE_GB:-16}   # left free for the watchers, which recheck a proof when its statement merges
[ $# -gt 0 ] || { echo "usage: [CAP_GB=7] $0 command [arguments...]" >&2; exit 64; }

if [ -r /proc/meminfo ]; then
    available=$(awk '/^MemAvailable:/ {print int($2/1048576)}' /proc/meminfo)
    if [ "$available" -lt $((cap + reserve)) ]; then
        echo "capped.sh: not started. ${available} GiB is available and this job may take ${cap} GiB with" \
             "${reserve} GiB kept in reserve. Wait for the running jobs to finish; do not start it uncapped." >&2
        exit 75
    fi
fi

if command -v systemd-run >/dev/null 2>&1 && systemd-run --user --scope -q true >/dev/null 2>&1; then
    exec systemd-run --user --scope -q -p MemoryMax="${cap}G" -p MemorySwapMax=0 -- "$@"
fi
echo "capped.sh: no systemd user scope here, so the cap is not enforced; running the command as it is." >&2
exec "$@"
