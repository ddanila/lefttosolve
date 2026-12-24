"""Finite local checks for the unbounded monic argument."""
from itertools import product
from math import gcd

from cubic_sieve import invariant, value


def possible(row, m):
    """Fixed point of traversing one period, keeping every singular edge."""
    heights = [value(row, k) % m for k in range(m+2)]
    if any(gcd(x, y, m) > 1 for x, y in zip(heights, heights[1:])):
        return False
    units = {b for b in range(m) if gcd(b, m) == 1}
    states = units
    while states:
        previous = states
        for x, y, z in zip(heights, heights[1:], heights[2:]):
            states = {c for c in units if any(
                (x*b*b+z-(b+c)*y) % m == 0 for b in states)}
        if states == previous:
            return True
        assert states < previous
    return False


def local():
    # For odd leading coefficient scale by its inverse modulo 8.
    for m, target in [(8, {3, 5, 7}), (5, {1, 2, 3})]:
        vals = {invariant((1, *bcd)) % m for bcd in product(range(m), repeat=3)
                if possible((1, *bcd), m)}
        assert vals == target
    even = {invariant(row) % 8 for row in product(range(8), repeat=4)
            if row[0] % 2 == 0 and row[1] % 2 and possible(row, 8)}
    assert even == {4}
    triples = {row for row in product(range(3), repeat=4)
               if gcd(*row[:2], 3) == 1 and invariant(row) % 3 == 0 and
               all(value(row, i) % 3 or value(row, i+1) % 3 for i in range(3))}
    assert triples == {(a, 0, 3-a, d) for a in (1, 2) for d in (1, 2)}


def add(P, Q, p):
    if not P:
        return Q
    if not Q:
        return P
    x, y = P
    u, v = Q
    if x == u and (y+v) % p == 0:
        return None
    s = ((3*x*x+18*x)*pow(2*y, -1, p) if x == u else (y-v)*pow(x-u, -1, p)) % p
    z = (s*s-9-x-u) % p
    return z, (s*(x-z)-y) % p


def multiples(r, G, p):
    assert (4*9**3+27*432*r) % p
    pts = {(x, y) for x, y in product(range(p), repeat=2)
           if (x**3+9*x*x+432*r-y*y) % p == 0}
    H = [None]
    g = G[0] % p, G[1] % p
    assert g in pts
    while (t := add(H[-1], g, p)) is not None:
        assert t in pts and t not in H
        H.append(t)
    good = [j for j, (x, y) in enumerate(H[1:], 1) if possible(
        (1, 0, (-x*pow(12, -1, p)-1) % p, y*pow(108, -1, p) % p), p)]
    return len(pts)+1, len(H), good


def verify():
    local()
    for r, G, q, rows in [
            (27, (0, 108), 13, [(10, 5, [1, 2, 4]), (20, 20, [5, 13, 15])]),
            (-27, (36, 216), 7, [(6, 6, [1, 5]), (24, 8, [2, 6])])]:
        actual = [multiples(r, G, p) for p in (q, 17)]
        assert actual == rows
        (a, m, left), (b, n, right) = actual
        full = b if r > 0 else a
        assert full == (n if r > 0 else m)
        index_test = a*b
        while gcd(index_test, full) > 1:
            index_test //= gcd(index_test, full)
        assert index_test == 1
        assert all((i-j) % gcd(m, n) for i in left for j in right)
        yield r, actual


if __name__ == '__main__':
    print(list(verify()))
