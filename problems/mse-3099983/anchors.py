"""Test all 2-by-2 anchors from https://math.stackexchange.com/q/3099983.

For fixed x < y, every integer z making x+z=u² and y+z=v² gives
(v-u)(v+u)=y-x. Enumerating divisor pairs of equal parity recovers
every possible z, including negative translations and u=0.
"""

from functools import cache
from itertools import combinations
from math import isqrt


@cache
def candidates(pair):
    x, y = sorted(pair)
    gap = y - x
    assert gap > 0
    return frozenset(
        ((gap // d - d) // 2) ** 2 - x
        for d in range(1, isqrt(gap) + 1)
        if gap % d == 0 and (gap // d - d) % 2 == 0
    )


def square(n):
    return n >= 0 and isqrt(n) ** 2 == n


def search(rows, cols):
    valid = four_by_five = 0
    for a in combinations(rows, 2):
        ys = candidates(a)
        for b in combinations(cols, 2):
            if not set(b) <= ys:
                continue
            valid += 1
            # Every further row must work with b. Every further column
            # must work with a. Keep both anchors in the common columns.
            neighbours = {}
            for x in candidates(b).difference(a):
                good = {y for y in ys if square(x + y)}
                if len(good) >= 5:
                    neighbours[x] = good
            extendible = False
            for i, j in combinations(sorted(neighbours), 2):
                shared = neighbours[i] & neighbours[j]
                if len(shared) < 5:
                    continue
                extendible = True
                for k, good in neighbours.items():
                    if k > j and len(shared & good) >= 5:
                        raise AssertionError(((*a, i, j, k), sorted(shared & good)))
            four_by_five += extendible
    return valid, four_by_five


if __name__ == "__main__":
    rows = [x * x - 360**2 for x in (360, 24696, 39060, 81480, 131460)]
    cols = [y * y for y in (360, 19240, 41535, 51480, 79560, 161928)]
    assert [
        (i, j)
        for i, x in enumerate(rows)
        for j, y in enumerate(cols)
        if not square(x + y)
    ] == [(2, 4), (3, 3)]
    for name, a, b, expected in (
        ("rows", rows, cols, (111, 102)),
        ("columns", cols, rows, (111, 78)),
    ):
        result = search(a, b)
        assert result == expected
        print(f"{name}: {result[0]} valid anchors, {result[1]} allow 4x5, none allow 5x5")
