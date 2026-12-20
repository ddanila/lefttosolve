"""Finite controls for cancellation, signed increments and CRT barriers."""
from collections import Counter
from fractions import Fraction
from math import gcd, lcm

from quantitative import inspect_seed
from test_reduced import block, step

TARGETS = (Fraction(9, 8), Fraction(5, 4), Fraction(4, 3), Fraction(7, 5),
           Fraction(3, 2), Fraction(7, 4), Fraction(15, 8))


def barriers(v, gain):
    """Cheapest products for each K fitting the remaining gain.

    Divide out all copies of each prime. Any composite divisor > 1
    costs at least one of its primes, distinct for coprime divisors.
    """
    assert v > 0
    cost, p = 1, 2
    while cost*p <= gain and v > 1:
        if v % p == 0:
            cost *= p
            yield cost
            while v % p == 0:
                v //= p
        p += 1


def valuation(x, p):
    assert x > 0 and p >= 2
    count = 0
    while x % p == 0:
        count += 1
        x //= p
    return count


def audit(u, v, inputs):
    """Include the seed denominator in the LCM for immediate divisibility."""
    L, raw = v, 1
    stats = Counter()
    initial, reduced, shared, gain = u, 1, 1, Fraction(1)
    last = None
    for b in inputs:
        x, y, g = step(u, v, b)
        F, f = gcd(L, b), gcd(raw, b)
        assert F**2 % g == 0
        stats['early exceptions'] += int(f**2 % g != 0)
        M, rem = divmod(L, v)
        L, raw = lcm(L, b), lcm(raw, b)
        N, rest = divmod(L, y)
        assert not rem and not rest and N*F == M*g
        assert N*N*(F**2//g) == M*M*g
        for p in (2, 3, 5, 7, 11):
            assert valuation(N, p)-valuation(M, p) == valuation(g, p)-valuation(F, p)
        reduced *= g
        shared *= F
        gain *= Fraction(g*x, u)
        V = N*x
        assert gain*initial == reduced*x == shared*V
        for a in range(1, 5):
            for c in range(1, 5):
                assert (reduced*x)**a*(shared*V)**c == (gain*initial)**(a+c)
        if last:
            old, jump = last
            delta = g*x-u
            assert (delta-old*old*jump) % u == 0
            for p in (3, 5, 7, 11, 13, 17, 19, 23):
                if u % p == 0 and jump*delta % p:
                    assert pow(jump*delta, (p-1)//2, p) == 1
                    stats['unit character checks'] += 1
            stats['reversals'] += int(delta*jump < 0)
            stats['edges'] += 1
        last = (b, x-u) if g == 1 else None
        stats['losses'] += int(g > 1)
        stats['steps'] += 1
        if 3*g*x <= 4*u:
            assert (u if g > 1 else 0)+3*x <= 3*u+3*max(0, x-u)
        u, v = x, y
    return stats


def windows(v, rows):
    """Use only the observed prefix. A truncated minimum is a local test."""
    stats = Counter()
    if not rows:
        return stats
    den, heights, costs = [], [], []
    L = v
    for b, _, x, g, _, _ in rows:
        costs.append(gcd(L, b))
        L = lcm(L, b)
        den.append(v)
        v = b*v//g
        heights.append(x*(L//v))
    start = rows[0][1]
    if min(heights) < start:
        return stats
    for t in TARGETS:
        for i, (_, _, x, g, _, _) in enumerate(rows):
            if g*x >= 2*start:
                break
            assert g == costs[i] == 1 and x >= start
            if x <= t*start:
                continue
            stats[str(t)] += 1
            peak = 0
            for j in range(i, -1, -1):
                _, a, z, _, _, _ = rows[j]
                peak = max(peak, z-a)
                for k, cost in enumerate(barriers(den[j], x-a), 1):
                    assert peak > k
                    stats['barriers'] += 1
                    stats[f'K={k}'] += 1
                    if den[0] % cost:
                        stats['acquired'] += 1
            break
    return stats


def survey():
    stats = Counter()
    for n in (5, 6, 8):
        A = 1 << (1 << n)
        for k in (8, 16, 32):
            for u in range(k, 2*k):
                for d in (-1, 1):
                    for shift in range(-32, 33):
                        v = (A+shift)*u-u-d
                        rows = inspect_seed(n, u, v, k, 6)
                        stats['seeds'] += 1
                        stats[f'depth {len(rows)}'] += 1
                        stats.update(audit(u, v, [r[0] for r in rows]))
                        stats.update(windows(v, rows))
    return stats


def grids():
    stats = Counter()
    for d in range(1, 9):
        u = 8*d+1
        _, v, _, _ = next(block(8, 8, u, d))
        rows = inspect_seed(8, u, v, 8, 8)
        stats.update(windows(v, rows))
        stats.update(audit(u, v, [r[0] for r in rows]))
        stats[f'depth {len(rows)}'] += 1
    return stats


if __name__ == '__main__':
    print('centered', survey())
    print('grid', grids())
