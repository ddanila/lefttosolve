"""Exact finite controls for the joint budget. Local indices start at zero."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd, lcm, prod

from frontier import band, square_ok
from search_orbit import centered, prior


@cache
def horizon(k, threshold=2):
    """Largest L with (1+1/k)^(2L) below threshold."""
    if k <= 0 or threshold <= 1:
        raise ValueError("need k positive and threshold above one")
    a, d, length = 1, 1, 0
    while a*(k+1)**2 < threshold*d*k*k:
        a *= (k+1)**2
        d *= k*k
        length += 1
    return length


def grid_start(k, length):
    """Least N >= 8 satisfying the two sufficient grid inequalities (d=1).

    Only check parameters. The terminal input would take exponentially
    many bits to construct. See Reduced.md for the existence proof.
    """
    if k < 8 or length <= 0:
        raise ValueError("use k >= 8 and positive length")
    u = 4*k+1
    H = prod(range(u, u+length+1))
    n = 8
    while (1 << (1 << n)) < max(4*(u+length), 4**length*H):
        n += 1
    return n


def inspect_seed(n, u, v, k, depth):
    """Return exact accepted transitions from the rational u/v at index n.

    The prefix LCM starts at one, q=v. On a finite prefix we can check
    a minimum only against the observed endpoints. Never infer a tail minimum.
    """
    if min(u, v, k) <= 0 or gcd(u, v) != 1 or min(n, depth) < 0:
        raise ValueError("invalid reduced seed or bounds")
    q, P, scale = v, 1, 1 << (1 << n)
    height = u*u
    gain, loss = Fraction(1), 1
    rows = []
    for _ in range(depth):
        b, (x, y, g) = centered(u, v)
        lo, hi = band(scale)
        delta = g*x-u
        if not lo <= b <= hi or delta == 0 or abs(delta)*k > u or b <= 2*g*x:
            break
        f = gcd(P, b)
        P = lcm(P, b)
        U, rem = divmod(q*P*x, y)
        assert not rem
        gain *= Fraction(g*x, u)
        loss *= g*f
        assert loss*x*U == gain**2*height
        if height <= x*U:
            assert loss <= gain**2
            if len(rows)+1 <= horizon(k):
                assert loss == 1
        if g == 1:
            assert prior(x, y, b) == (u, v)
        if rows and rows[-1][3] == 1:
            a, prev, _, _, _, _ = rows[-1]
            assert ((g*x-u)-(u-prev)*a*a) % u == 0
            assert square_ok(prev, u, g*x)
        rows.append((b, u, x, g, f, x*U))
        u, v, scale = x, y, scale*scale
    return rows


def survey(k, radius=32, depth=6):
    """Scan all specified seeds, including both signs of the first jump."""
    counts, levels, signs = Counter(), Counter(), Counter()
    if k < 8 or radius < 0 or depth < 1:
        raise ValueError("use k >= 8 and nonempty search bounds")
    base = 1 << 256
    words = set()
    for u in range(k, 2*k):
        for d in (-1, 1):
            for shift in range(-radius, radius+1):
                v = (base+shift)*u-(u+d)
                rows = inspect_seed(8, u, v, k, depth)
                counts["seeds"] += 1
                levels[len(rows)] += 1
                if rows:
                    words.add((u,)+tuple(r[2] for r in rows))
                if rows and rows[0][3] == 1:
                    counts["first_clean"] += 1
                if rows and min(r[5] for r in rows) >= u*u:
                    counts["finite_low"] += 1
                    assert d == 1
                    counts["longest_low"] = max(counts["longest_low"], len(rows))
                if len(rows) >= 2:
                    counts["pairs"] += 1
                    if rows[1][3] == 1:
                        counts["clean_pairs"] += 1
                        e = rows[1][2]-rows[1][1]
                        signs[(d, e)] += 1
                        if e == -d:
                            counts["reverse"] += 1
                if rows and all(g == f == 1 for _, _, _, g, f, _ in rows):
                    counts["all_clean"] += 1
                counts["g"] += sum(r[3] > 1 for r in rows)
                counts["f"] += sum(r[4] > 1 for r in rows)
    counts["words"] = len(words)
    return counts, levels, signs


if __name__ == '__main__':
    for k in (8, 16, 32, 64, 128):
        c, levels, signs = survey(k)
        print(k, horizon(k), horizon(k, 4), grid_start(k, horizon(k, 4)+1),
              dict(c), dict(sorted(levels.items())), dict(sorted(signs.items())))
