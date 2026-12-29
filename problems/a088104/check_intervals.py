"""Check the real interval from 396738 up to 3,800,000 with integer arithmetic."""

from fractions import Fraction
from math import isqrt


def exp_above(numerator, endpoint):
    """The first 49 Taylor terms are a strict lower bound at a positive input."""
    u = Fraction(numerator, 100)
    term = total = Fraction(1)
    for k in range(1, 49):
        term *= u / k
        total += term
    if not (u > 0 and total > endpoint):
        raise ValueError((u, endpoint))


def intervals(start, stop):
    """Yield [a,p) in order, splitting at every prime, including the last one."""
    flags = bytearray([1]) * (stop + 1)
    flags[:2] = bytes(2)
    for d in range(2, isqrt(stop) + 1):
        if flags[d]:
            flags[d*d::d] = bytes((stop - d*d) // d + 1)
    a = start
    for p in range(start + 1, stop + 1):
        if flags[p]:
            yield a, p
            a = p
    if a != stop:
        raise ValueError("Upper endpoint must be prime")


def verify(start):
    bounds = [(400000, 1290), (498000, 1312), (1200000, 1400), (3800021, 1600)]
    for endpoint, u in bounds:
        exp_above(u, endpoint)
    i = count = 0
    worst, critical = Fraction(0), None
    for a, p in intervals(start, bounds[-1][0]):
        while p > bounds[i][0]:
            i += 1
        u = bounds[i][1]
        # For a ≤ x < p, log x < u/100. Compare (p-a)*25*(u/100)^2 with a.
        lhs, rhs = (p - a) * 25 * u**2, 10000 * a
        if not (1 < a < p and lhs <= rhs):
            raise ValueError((a, p, u))
        if lhs * worst.denominator > rhs * worst.numerator:
            worst, critical = Fraction(lhs, rhs), (a, p, u)
        count += 1
    print(start, count, "worst ratio", worst, "at", critical)
    return count, critical


if __name__ == "__main__":
    verify(396738)
    verify(440000)
