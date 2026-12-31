"""Audit the finite interval and the constants in Deléglise–Nicolas §5."""

from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import sys


SCALE = 10**18
N = 1_000_000


def log_unit(z):
    """Enclose log((1+z)/(1-z)) in scaled integers, for 0 <= z <= 1/3.

    Use the first 24 positive terms. The remaining terms are bounded
    by a geometric series, replacing all denominators by 49.
    """
    assert 0 <= z <= Q(1, 3)
    v = 2 * SCALE * sum(z**i / i for i in range(1, 49, 2))
    t = v + 2 * SCALE * z**49 / (49 * (1 - z*z))
    return v.__floor__(), t.__ceil__()


LO2, HI2 = log_unit(Q(1, 3))


@lru_cache(maxsize=None)
def logs(x):
    """Rigorous integer bounds for SCALE times log x when x is rational."""
    x = Q(x)
    if x < 1:
        assert x > 0
        lo, hi = logs(1 / x)
        return -hi, -lo
    b = x.numerator.bit_length() - x.denominator.bit_length()
    if x < (1 << b):
        b -= 1
    r = x / (1 << b)
    lo, hi = log_unit((r - 1) / (r + 1))
    return lo + b * LO2, hi + b * HI2


def log_lower(n):
    """Round the mantissa down to a grid with spacing 1/1024."""
    k = n.bit_length() - 1
    return k * LO2 + logs(Q((n * 1024) >> k, 1024))[0]


def check_finite(values, table):
    data = table.read_bytes()
    assert sha256(data).hexdigest() == "27005784caaf4bb44362b685823d00285675636c2796d9cc2d4e2963e8866ea5"
    oeis = [tuple(map(int, row.split())) for row in data.splitlines() if row.strip()]
    assert len(oeis) == 10_000
    _, top = logs(215)
    count = 0
    with values.open() as stream:
        for i, line in enumerate(stream, 1):
            n, p = map(int, line.split())
            assert n == i and 0 < p <= n
            if i <= len(oeis):
                assert (n, p) == oeis[i-1]
            if n == 215:
                assert p == 43
            elif n >= 4:
                assert 215*p*p*top < 43**2*n*log_lower(n), (n, p)
            count += 1
    assert count == N
    print(count, "budgets checked, 10,000 tabulated terms match, unique maximum on 4..1000000 at 215")


def sieve(bound):
    ok = bytearray(b"\x01") * (bound + 1)
    for p in range(2, isqrt(bound) + 1):
        if ok[p]:
            ok[p*p::p] = b"\x00" * ((bound - p*p)//p + 1)
    return [p for p in range(2, bound + 1) if ok[p]]


def check_tail():
    y, a = Q("4703.39"), Q("1.2654")
    assert 12 <= y and y*y*SCALE < a*a*N*logs(N)[0]
    assert 215*a*a*logs(215)[1] < 43**2*SCALE
    primes = sieve(410_000)
    assert primes[-3] >= 396833 and logs(396833)[0] > 12*SCALE

    # Formula (2.25) gives p_i/p_(i+1) >= 3600/3601 at and above
    # 396833. It therefore controls every ratio omitted from the sieve.
    ratios = {}
    for d in (2, 3):
        v = Q(3600, 3601)**d
        for i in range(len(primes)-1, d-1, -1):
            p = primes[i]
            if primes[i-d] * v.denominator < p * v.numerator:
                v = Q(primes[i-d], p)
            ratios[d, p] = v

    # Rebuild a slightly rounded-down sequence. For each trial interval
    # count its actual intersections with all previous J. Future J lie
    # above beta. Rounding alpha down only enlarges the prime interval.
    gam = [Q(0), Q(1, 2)]
    grid = 10**13
    for k in range(1, 22):
        beta = gam[k]**2
        p = next(p for p in primes if p > beta*y)
        for d in (2, 3):
            u = beta * ratios[d, p]
            g = Q(((1 + u)*grid/2).__floor__(), grid)
            alpha = 2*g - 1
            hits = [j for j in range(k) if gam[j] < beta and alpha < gam[j+1]]
            if len(hits) < d:
                break
        assert 0 < len(hits) < d and 0 < alpha <= u < beta < gam[k] < g < 1
        gam.append(g)

    g = gam[21]
    assert Q("0.890159") < g < Q("0.890160")
    # Formulas (2.14), (2.15) yield theta(x)/x >= 0.9794 for x >= 10000.
    assert logs(10**8)[0] > SCALE * 18
    theta, theta_min = 0, Q("0.9794")
    for p in primes:
        if p > 10_000:
            break
        if p > y*g:
            theta_min = min(theta_min, Q(theta, p*SCALE))
        theta += logs(p)[0]
    penalty = 20 * logs(y)[1] + sum(logs(x)[1] for x in gam[1:22])
    D = g*theta_min - Q(penalty, SCALE)/y
    assert D > Q("0.8327104")
    assert Q("1.05314") / D < Q("1.26474") < a
    print("21 intervals checked. D20 > 0.8327104. Tail ratio <= 1.2654.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    check_tail()
    check_finite(*map(Path, sys.argv[1:]))
