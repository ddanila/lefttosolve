#!/usr/bin/env bash
# Run from the repository root in Linux, using a local read-only release.
set -euo pipefail
audit="$(cd "$(dirname "$0")" && pwd)"
root="$(realpath "${1:?Supply the path to the pristine Patterson release}")"
mode="${2:?Choose sources, 3-13, 14-20, 21, 22, 23-49, 50+ or examples}"
case "$mode" in
    sources|3-13|14-20|21|22|23-49|50+|examples) ;;
    *) echo "Unknown check" >&2; exit 64 ;;
esac
test -f "$root/SHA256SUMS"
exec scripts/capped.sh timeout 1800 env -i PATH=/usr/bin:/bin HOME=/tmp LANG=C.UTF-8 LC_ALL=C.UTF-8 \
    OMP_NUM_THREADS=1 bwrap --unshare-all --die-with-parent --new-session \
    --ro-bind /usr /usr --ro-bind /lib /lib --ro-bind /lib64 /lib64 --ro-bind /bin /bin \
    --ro-bind /etc/alternatives /etc/alternatives --ro-bind /etc/ld.so.cache /etc/ld.so.cache \
    --proc /proc --dev /dev --tmpfs /dev/shm --tmpfs /tmp \
    --ro-bind "$root" /pkg --ro-bind "$audit" /audit --chdir /pkg \
    bash -euo pipefail -c '
        # Check the pinned manifest using the local checker before running release code.
        python3 -Bu /audit/check.py /pkg
        case "$1" in
            sources)
                python3 -IB track/check_sources.py
                python3 -IB track/closure.py SunResolution | cmp - track/SunResolution.tsv
                python3 -Bu /audit/regenerate.py /pkg /tmp/generated
                python3 -Bu /audit/check.py /pkg /tmp/generated
                ;;
            21)
                cd snapshot/research/sun-lcm
                sha256sum --quiet -c SHA256SUMS
                cp -R small/replay21 /tmp/
                cd /tmp/replay21
                cp /audit/replay21.py .
                g++ -std=c++17 -O3 -Wall -Wextra moments.cpp -lgmpxx -lgmp -o moments
                python3 -Bu replay21.py
                ;;
            *)
                cd snapshot/research/sun-lcm
                bash run_all.sh "$1"
                ;;
        esac
    ' sun-check "$mode"
