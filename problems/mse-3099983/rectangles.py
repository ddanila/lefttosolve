"""Verify the one-gap output and look for rational fifth rows."""

import sys
from itertools import combinations
from math import gcd, isqrt

from anchors import square
from rational import divisors


def grids(lines):
    for line in lines:
        if line.startswith("WITNESS"):
            raise AssertionError(line)
        if not line.startswith("rectangle "):
            continue
        gap, p, q, u, *others = map(int, line.split()[1:])
        rows = sorted([0, gap, p * p - u * u, q * q - u * u])
        cols = [y * y for y in [u] + others]
        yield normalize(rows, cols)


def normalize(rows, cols):
    assert len(set(rows)) == len(rows) == 4 and len(set(cols)) == len(cols) == 5
    sums = [x + y for x in rows for y in cols]
    assert all(square(s) for s in sums)
    scale = gcd(*map(isqrt, sums)) ** 2
    return (
        tuple(sorted((x - min(rows)) // scale for x in rows)),
        tuple(sorted((y + min(rows)) // scale for y in cols)),
    )


def extend(cols, limit):
    # Pick a difference divisible by four with few oriented factor pairs.
    pairs = [
        (divisors((y - x) // 4), x, y)
        for x, y in combinations(cols, 2)
        if (y - x) % 4 == 0
    ]
    ds, x, y = min(pairs, key=lambda p: len(p[0]))
    factors = [(f, (y - x) // 4 // f) for f in ds]
    rest = [z - x for z in cols if z not in (x, y)]
    for a in range(1, isqrt(limit) + 1):
        for b in range(a, limit // a + 1):
            if gcd(a, b) != 1:
                continue
            d = a * b
            aa, bb, dd = a * a, b * b, d * d
            first = rest[0] * dd
            for f, g in factors:
                u = abs(f * aa - g * bb)
                if gcd(u, d) != 1:
                    continue
                s = u * u
                if square(s + first) and all(square(s + z * dd) for z in rest[1:]):
                    yield s - x * dd, d


if __name__ == "__main__":
    raw = list(grids(sys.stdin))
    distinct = set(raw)
    print(len(raw), "rectangles,", len(distinct), "distinct", flush=True)
    assert (len(raw), len(distinct)) == (35, 8)
    todo = sorted(distinct)
    for i, (rows, cols) in enumerate(todo):
        print(i, rows, tuple(map(isqrt, cols)), flush=True)
        for four in combinations(cols, 4):
            found = set(extend(four, 10000))
            original = {(x, 1) for x in rows}
            assert original <= found
            (omitted,) = set(cols) - set(four)
            for x, d in sorted(found - original):
                dd = d * d
                if square(x + omitted * dd):
                    raise AssertionError(("5x5", rows, cols, x, d))
                # Swap the omitted column for the new row and transpose.
                grid = normalize([y * dd for y in four], [r * dd for r in rows] + [x])
                if grid not in distinct:
                    distinct.add(grid)
                    todo.append(grid)
                print(
                    "move",
                    i,
                    todo.index(grid),
                    "omit",
                    omitted,
                    "add",
                    x,
                    d,
                    flush=True,
                )
