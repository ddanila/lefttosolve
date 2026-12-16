"""Exclude supports below size five and screen five-prime half-periods."""

from fractions import Fraction
from math import isqrt, lcm, prod

from check_period_bound import best_overlap, insufficient_capacity, predecessor_bounds

CUTOFF = 1_000_000
SUPPORT = 5


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def smooth(primes, limit):
    """Enumerate positive integers up to limit supported on the given primes."""
    if not primes:
        yield 1
        return
    p, *rest = primes
    power = 1
    while power <= limit:
        for n in smooth(rest, limit // power):
            yield power * n
        power *= p


def excluded(pool, mass):
    """Allow unlisted moduli up to the residual mass on either side."""
    if mass < 2:
        return True
    pool = pool[:120]
    core = min(12, len(pool))
    if not core:
        return False
    scale = lcm(mass.denominator, *pool)
    bounds = predecessor_bounds(scale, pool, core)
    remainder = mass * scale - sum(scale // d for d in pool)
    assert remainder >= 0 and remainder.denominator == 1
    for coloring in range(1 << (core - 1)):
        fixed = [0, 0]
        optional = [(remainder.numerator, remainder.numerator)]
        for j, choices in enumerate(bounds):
            size = scale // pool[j]
            if j < core:
                side = coloring >> j & 1
                fixed[side] += size - best_overlap(choices, coloring if side else ~coloring)
            else:
                optional.append((
                    size - best_overlap(choices, ~coloring),
                    size - best_overlap(choices, coloring),
                ))
        if not insufficient_capacity(scale, fixed, optional):
            return False
    return True


def check(survivors, prefix=()):
    """Branch on the smallest remaining prime until the whole tail is excluded."""
    total = prod((Fraction(p, p - 1) for p in prefix), start=Fraction(1))
    invalid = Fraction(0)
    pool = []
    for d in smooth(prefix, CUTOFF):
        if d == 1 or not prime(2 * d + 1):
            invalid += Fraction(1, d)
        else:
            pool.append(d)
    pool.sort()
    if not excluded(pool, total - invalid):
        if len(prefix) < SUPPORT:
            raise SystemExit(f"Unresolved smaller support {prefix}")
        survivors.append(prefix)
        return 1
    nodes = 1
    remaining = SUPPORT - len(prefix)
    if not remaining:
        return nodes
    p = prefix[-1] + 1 if prefix else 2
    while True:
        if prime(p):
            bound = total * Fraction(p, p - 1) ** remaining - invalid
            if excluded(pool, bound):
                return nodes
            nodes += check(survivors, prefix + (p,))
        p += 1


if __name__ == "__main__":
    survivors = []
    visited = check(survivors)
    print(f"Excluded all supports of size below {SUPPORT} in {visited} nodes.")
    print(f"Remaining supports of size {SUPPORT}: {len(survivors)}")
    for support in survivors:
        print(support)
