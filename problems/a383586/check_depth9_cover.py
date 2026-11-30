"""Check depth-nine coverage from the three exact interval-verifier outputs."""

from math import isqrt
from pathlib import Path
import sys


def has_published_divisor(total):
    return any(total % factor == 0 and 6881 <= total // factor <= 22687
               for factor in range(2, isqrt(total) + 1))


def main(filenames):
    exceptions = [set(map(int, Path(name).read_text().split())) for name in filenames]
    assert len(exceptions) == 3
    common = set.intersection(*exceptions)
    assert len(common) == 10673
    remaining = sorted(total for total in common if not has_published_divisor(total))
    rows = [tuple(map(int, row.split())) for row in
            Path(__file__).with_name("depth9_witnesses.txt").read_text().splitlines()]
    assert len(rows) == 2704
    assert [row[0] for row in rows] == remaining
    assert all(len(row) == 5 and min(row[1:]) > 0 and sum(row[1:]) == row[0] for row in rows)
    print("All 2,704 unscaled exceptions have a supplied depth-nine witness.")


if __name__ == "__main__":
    main(sys.argv[1:])
