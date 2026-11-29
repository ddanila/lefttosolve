"""Check the pairwise crossing formula for midpoint-aligned polygons."""
import argparse
from math import gcd
from pathlib import Path


def pair_crossings(m, n):
    """Count alternating endpoint pairs by integer comparisons of angles."""
    turn = 2 * m * n
    total = 0
    for a in range(n, turn, 2 * n):
        b = (a + 2 * n) % turn
        for c in range(m, turn, 2 * m):
            d = (c + 2 * m) % turn
            if c in (a, b) or d in (a, b):
                continue
            c_inside = 0 < (c - a) % turn < 2 * n
            d_inside = 0 < (d - a) % turn < 2 * n
            total += c_inside != d_inside
    return total


def formula(m, n):
    common = gcd(m, n)
    shared = common if m // common % 2 == n // common % 2 == 1 else 0
    return 2 * (m - shared)


def verify(bfile):
    for n in range(4, 38):
        for m in range(3, n):
            actual = pair_crossings(m, n)
            expected = formula(m, n)
            if actual != expected:
                raise ValueError(f"pair {(m, n)} gives {actual}, expected {expected}")

    rows = {}
    for line in bfile.read_text().splitlines():
        line = line.split("#", 1)[0].strip()
        if line:
            n, count = map(int, line.split())
            rows[n] = count

    cumulative = 0
    for n in range(3, max(rows) + 1):
        cumulative += sum(formula(m, n) for m in range(3, n))
        if n in rows and cumulative != rows[n]:
            raise ValueError(f"row {n} gives {cumulative}, expected {rows[n]}")
    return len(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bfile", type=Path)
    print(verify(parser.parse_args().bfile))
