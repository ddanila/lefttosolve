"""Audit moving-target constants and fixed-origin power centers with exact integers."""
from collections import Counter
from fractions import Fraction
from math import gcd
from random import Random

from cross_cost import follow
from moving_phase import phase


def limits(D):
    """Integer upper bounds, replacing logarithms by their positive arguments."""
    assert D >= 1
    g = (100*D*D-1).bit_length()
    f = 0
    for r in range(1, D+1):
        m, z = r+1, 2*(r+2)*D
        count = (2**32*6**4*z**2 if r == 1
                 else 8**((m+9)**2)*6**(m+4)*z**2)
        f = f+1+count*(f+g)
    return 1000*(D+1)**4, g, f.bit_length(), 2**32*5**4*(6*D)**2


def profile(path, start, stop):
    """Use only the supplied finite edges. Returns stripped hits and scaled heights."""
    assert 0 <= start < stop <= len(path.b)
    entering = common = path.v[start]
    hits = G = P = 1
    previous = None
    xs = []
    for i in range(start, stop):
        b, u, v, g = path.b[i], path.u[i], path.v[i], path.g[i]
        x, y = G*u, G*g*path.u[i+1]
        xs.append(x)
        primitive = v+b*u
        assert gcd(u, v) == 1 and G*primitive == 2*b*x-y
        assert gcd(common, primitive) == gcd(common, b)
        hits *= gcd(common, primitive)
        M = P*G*primitive
        if previous is not None:
            a, w, z = previous
            assert M-a*a == w*w*(2*z*y-x*x) > 0
        previous = M, P, x
        P = 2*x*P*P
        G *= g
        common = gcd(common, path.v[i+1])
        assert G % ((entering//common)*hits) == 0
    xs.append(y)
    return hits, G, xs


def rational_center(u, v, b, A):
    # The nearest short continued-fraction candidate at denominator <= sqrt(A)/4.
    c = Fraction(v+b*u, 2*A)
    a = c.limit_denominator(1 << ((A.bit_length()-1)//2-2))
    if a != c:
        assert (a-c)**2*A**3 >= 4
    return a == c


def scan(trials=3000):
    rng, counts = Random(263), Counter()
    best = None
    for _ in range(trials):
        u = rng.randrange(16, 97)
        w = rng.randrange(u-u//8, u+u//8+1)
        if gcd(w, u) != 1:
            continue
        b = 65536+rng.randrange(-512, 513)
        v = b*u-w
        p = follow(u, v, 4, 8)
        counts['starts'] += 1
        counts['exact short center'] += rational_center(u, v, b, 65536)
        for i in range(len(p.b)):
            for j in range(i+1, len(p.b)+1):
                hit, cost, xs = profile(p, i, j)
                counts['windows'] += 1
                counts['paid'] += hit > 1
                if cost != 1:
                    continue
                counts['clean'] += 1
                d, a, powers = phase(xs)
                if d == (1 << len(xs))-1:
                    counts['maximal'] += 1
                # Represent the height a*t^(1/d) exactly by a and factored t.
                candidate = (d, xs, a, powers, u, v, i, j)
                if best is None or candidate > best:
                    best = candidate
    return counts, best


if __name__ == '__main__':
    for degree in (2, 3, 5):
        print(degree, limits(degree))
    print(scan())
