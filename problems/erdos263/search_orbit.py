"""Finite exact checks for centered orbits and the gap-three family."""
from collections import Counter
from math import gcd, isqrt

from test_reduced import step


def centered(u, v):
    """Forward map with ties rounded up."""
    b = 1 + (2*v+u)//(2*u)
    return b, step(u, v, b)


def prior(u, v, b):
    """Return a cancellation-free predecessor or None."""
    a, rem = divmod(v, b)
    if rem:
        return None
    r, rem = divmod(a+u, b)
    if rem or gcd(r, a) != 1:
        return None
    return r, a


def family(y, side):
    if side:
        return y+3, 2*(y+1)*(y+2)
    return y, (2*y+1)*(y+1)


def divisors(n):
    for i in range(1, isqrt(n)+1):
        if n % i == 0:
            yield i
            if i*i != n:
                yield n//i


def lift_odd(b, side, scale):
    """For odd b solve v(y)+scale*b*u(y) = 0 mod b^2 by a single lift."""
    assert b > 1 and b % 2
    for p in divisors(b):
        q = b//p
        if gcd(p, q) != 1:
            continue
        # y = -1 mod p, and either -2 or -1/2 mod q.
        other = -2 if side else -pow(2, -1, q)
        r = (p*(((other+1)*pow(p, -1, q)) % q)-1) % b
        u, v = family(r, side)
        slope = 4*r+(6 if side else 3)
        yield r+b*((-(v//b+scale*u)*pow(slope, -1, b)) % b)


def lift(b, side):
    """Include even denominators by lifting the 2-part one bit at a time."""
    scale = b & -b
    odd = b//scale
    roots = [0]
    mod = 1
    while mod < scale*scale:
        roots = [j for i in roots for j in (i, i+mod)
                 if (family(j, side)[1]+b*family(j, side)[0]) % (2*mod) == 0]
        mod *= 2
    if not roots:
        return
    for r in (lift_odd(odd, side, scale) if odd > 1 else [0]):
        for t in roots:
            yield r+odd*odd*((t-r)*pow(odd*odd, -1, mod) % mod)


def third(hits, side, tolerance=5):
    """All extensions with prior numerator ratio in [4/5,6/5]."""
    for y, choices in hits.items():
        for b in choices:
            u, v = prior(*family(y, side), b)
            # If r >= 4u/5 then 4u*h^2 <= 5(v+h*u).
            for h in range(1, 3+isqrt(2*v//u)):
                state = prior(u, v, h)
                if state and tolerance*abs(state[0]-u) <= u:
                    assert centered(*state) == (h, (u, v, 1))
                    yield y, b, h


def extensions(limit, tolerance=5):
    """Positive multiples of six and a fixed size band."""
    hits = [{}, {}]
    for b in range(2, limit+1):
        for side in range(2):
            for y in lift(b, side):
                if not y or y % 6 or not 3*y <= 2*b*b <= 5*y:
                    continue
                u, v = family(y, side)
                r, a = prior(u, v, b)
                assert step(r, a, b) == (u, v, 1)
                if tolerance*abs(r-u) <= u:
                    assert centered(r, a) == (b, (u, v, 1))
                    hits[side].setdefault(y, []).append(b)
    return hits


def escape(u, v, depth, shift=0):
    """Absorbing certificates for the centered map, starting at index shift."""
    a = 1 << (1 << shift)
    for n in range(depth+1):
        if u == 1:
            return n, "unit"
        if 2*v >= 3*u*a:
            return n, 'above'
        if a >= 4 and 4*v <= u*a:
            return n, 'below'
        if n < depth:
            _, (u, v, _) = centered(u, v)
            a *= a
    return depth, 'undecided'


def scan(limit, depth, shift=0):
    """Test every reduced seed in (0,1) of denominator at most limit."""
    counts = Counter()
    longest = None
    for v in range(2, limit+1):
        for u in range(1, v):
            if gcd(u, v) != 1:
                continue
            n, result = escape(u, v, depth, shift)
            counts[result] += 1
            if longest is None or n > longest[0]:
                longest = n, u, v
    return dict(sorted(counts.items())), longest


if __name__ == '__main__':
    for shift in range(5):
        print('shift', shift, scan(128, 16, shift))
    left, right = extensions(10000)
    print('distinct y', len(left), len(right))
    print('common y', sorted(left.keys() & right.keys()))
    for i, hits in enumerate((left, right)):
        print('third step', i, list(third(hits, i))[:10])
