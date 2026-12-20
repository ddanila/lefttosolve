"""Exact reconstruction for Triples263.good and finite orbit experiments."""
from fractions import Fraction
from math import gcd

from search_orbit import scan


def decode(b, c):
    """Primitive pair witness (u,p,t), or None. All arithmetic is exact."""
    if b < 3 or c < 1:
        return None
    # A witness approximates (b+c-1)/b² within 1/b². Different rationals
    # of denominator < b/2 are separated by more than 4/b².
    ratio = Fraction(b+c-1, b*b).limit_denominator((b-1)//2)
    u, p = ratio.as_integer_ratio()
    t = (b+c)*p - b*b*u
    if u > 0 and 0 < t < 2*p:
        return u, p, t
    return None


def predict(b, c):
    """The unique positive d completing this pair, or None."""
    state = decode(b, c)
    if state is None:
        return None
    _, p, t = state
    if 2*t >= c:
        return None
    # d must be within strictly less than 1/2 of 1-c+c²p/t.
    d = 1-c+(2*c*c*p+t)//(2*t)
    s = (c+d)*t-c*c*p
    if d > 0 and t < 2*s < 3*t:
        return d
    return None


def audit(values):
    """Return first failed triple index and cumulative primitive charges
    for the passing triples strictly before it. None means a finite pass.
    """
    cost = 1
    for i, (b, c, d) in enumerate(zip(values, values[1:], values[2:])):
        if predict(b, c) != d:
            return i, cost
        _, p, _ = decode(b, c)
        cost *= gcd(p, b*b)
    return None, cost


if __name__ == '__main__':
    for start in range(5):
        counts, longest = scan(512, 16, start)
        print(start, counts, longest)
