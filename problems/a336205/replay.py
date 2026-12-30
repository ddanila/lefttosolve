#!/usr/bin/env python3
"""Replay five disjoint boxes and check their counts for A336205."""
from pathlib import Path
import os
import subprocess
import sys

# |z| lower/upper, |t| lower/upper, progressions, candidates, square tests
BANDS = [
    (1000000001, 200000000000, 1, 10000000, 4941900, 1864705119987, 1849757),
    (1000000001, 12000000000, 10000001, 100000000, 44470704, 12515489748, 827325),
    (12000000001, 200000000000, 10000001, 100000000, 44470704, 213901078728, 4703470),
    (1000000001, 12000000000, 100000001, 1000000000, 444764934, 12516687289, 825786),
    (12000000001, 200000000000, 100000001, 1000000000, 444764934, 213921766175, 14195208),
]


def check_box():
    boundaries = sorted({a for _, _, lo, hi, *_ in BANDS for a in (lo, hi + 1)})
    assert boundaries[0] == 1 and boundaries[-1] == 1000000001
    for m in boundaries[:-1]:
        expect = 1000000001
        for low, high, lo, hi, *_ in sorted(BANDS):
            if lo <= m <= hi:
                assert low == expect
                expect = high + 1
        assert expect == 200000000001
    assert sum(t[5] for t in BANDS) == 2317560141927
    # At b=3h-1 and m=10^9, the difference between the two bounds
    # decreases for h>=m. See the derivative in README.md.
    m = 10**9
    h = 1282440699
    b = 3*h - 1
    gap = m*(3*b*b + 3*m*b + m*m - 3) - 27*h*h*(h+1) - 192514
    assert gap == 18610306484403368586
    assert -81 + 54 + 9 < 0
    assert sum(t[6] for t in BANDS) == 22401546


def main():
    check_box()
    if sys.argv[1:] == ["--check-box"]:
        print("Five disjoint bands cover the box.")
        return
    exe = Path(sys.argv[1]).resolve()
    for row in BANDS:
        args = [exe, "7130", *map(str, row[:4]), "stream"]
        p = subprocess.run(args, check=True, capture_output=True, text=True,
                           env={**os.environ, "OMP_NUM_THREADS": "4"})
        if p.stdout:
            raise RuntimeError(f"Possible witnesses in {row[:4]}\n{p.stdout}")
        vals = tuple(map(int, p.stderr.split()[:-1]))
        if vals != (7130, *row, 0):
            raise RuntimeError(f"Unexpected counts for {row}\n{p.stderr}")
        print(p.stderr.rstrip(), flush=True)
    print("All five bands matched. No representation in the specified box.")


if __name__ == "__main__":
    main()
