"""Enumerate both triangular grids independently, testing all allowed moduli."""
from collections import Counter
from math import gcd, isqrt
from pathlib import Path
import re


def squares(m, start=0):
    return {y * y % m for y in range(start, m)}


def parent_test(g, x, j, n):
    """Return one violated primality requirement from the preceding reduction."""
    k = 32 * g - 3 * j - 2
    p = 80 * g - 6 * (x + j) - 9
    b, rem = divmod(4 * p + 4 * k - 16 * g - 1, 3)
    assert rem == 0 and n == k * (2 * k - 1) + 32 * g * p
    for name, value in (("p", p), ("b", b)):
        for f in range(2, isqrt(value) + 1):
            if value % f == 0:
                return f"{name} = {value} = {f} * {value // f}"
    raise AssertionError((g, x, j, n, p, b))


def grid(g):
    bound = (16 * g - 10) // 6
    small = [(m, squares(m, 1)) for m in range(2, 24) if gcd(30, m) == 1]
    # The triangular bound makes 192g - 9 - 12j > 160g.
    # Both cutoffs below are conservative, as checked for every survivor.
    lo = 18 * (6 * g) ** 2
    hi = 4608 * g**2
    windows = []
    for e in range(1, hi.bit_length()):
        d = 2**e
        if 2 * (3 * d) ** 2 > hi:
            break
        for m in range(1, 8 * d - 2, 2):
            low = 2 * (3 * d * m) ** 2
            if low > hi:
                break
            high = 3 * d * (8 * d - 3) * m**2
            if gcd(m, 3) == 1 and high >= lo:
                windows.append((low, high, m, d, squares(m)))
    windows.sort(key=lambda t: t[2])
    exceptions = []
    counts = Counter()
    witnesses = Counter()
    for j in range(bound + 1):
        a = (192 * g - 9 - 12 * j) ** 2
        for x in range(bound + 1 - j):
            if x % 3 == 0:
                continue
            b = a - 384 * g * (4 * x + 3)
            counts['grid'] += 1
            if b % 5 not in (2, 3):
                continue
            counts['mod5'] += 1
            for m, sq in small:
                if b % m in sq:
                    counts[m] += 1
                    break
            else:
                counts['surviving'] += 1
                n, r = divmod(b - 1, 8)
                assert r == 0 and lo <= n <= hi
                for low, high, m, d, sq in windows:
                    if low <= n <= high and b % m in sq:
                        witnesses[d, m] += 1
                        break
                else:
                    print(g, x, j, n, parent_test(g, x, j, n))
                    exceptions.append((x, j, n))
    assert sum(witnesses.values()) + len(exceptions) == counts["surviving"]
    print(g, counts["grid"], counts["mod5"], counts["surviving"], len(exceptions))
    return exceptions


if __name__ == "__main__":
    lean = Path(__file__).with_name("BoundedGrid.lean").read_text()
    examples = lean.split("def examples", 1)[1].split("private def passes", 1)[0]
    expected = [tuple(map(int, row)) for row in re.findall(r"\((\d+), (\d+), (\d+)\)", examples)]
    assert len(expected) == 8
    first = grid(1024)
    second = grid(2048)
    assert first == expected and not second
