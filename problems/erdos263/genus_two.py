"""Exact bounded checks for the two backward discriminant curves."""
from fractions import Fraction
from math import gcd, isqrt

from smooth_cover import exclusions


def points(bound):
    """Use sign symmetry, returning positive reduced parameters only."""
    for b in range(1, bound+1):
        for a in range(1, bound+1):
            if gcd(a,b) != 1:
                continue
            delta = a*a
            for sign in (-1,1):
                u = sign*(delta-b*b)
                value = u**3 - 48*u*b**4 + 16*b**6
                if value >= 0 and isqrt(value)**2 == value:
                    yield sign, Fraction(a,b), Fraction(isqrt(value),b**3)


def candidates(sign, r, y):
    X = r*r
    if sign == -1:
        a, b = 16+X*X-X, 4-8*X
    else:
        a, b = 64+X-X*X, 4*X-8
    c = (1-X)**2
    assert b*b-a*c == X*y*y and a
    for t in ((-b+r*y)/a, (-b-r*y)/a):
        assert a*t*t+2*b*t+c == 0
        if not t or (sign == 1 and t*t == 1):
            continue
        D = 1+t*t if sign == -1 else 1/(1-t*t)
        v, w = ((-1-4*t)/r, r) if sign == -1 else (r,(-1+8*t)/r)
        # Compare constant and sqrt(D) coefficients of the second square.
        assert v*v+D*w*w == 1+D+(16*t if sign == -1 else -8*t*D)
        assert 2*v*w == -2+(-8*t if sign == -1 else 16*t)
        yield D


def witness(D):
    for p in (11,19):
        if D.denominator % p == 0:
            continue
        c = (1-D.numerator*pow(D.denominator,-1,p)) % p
        bad = exclusions(p)
        if c not in bad:
            continue
        r,j = bad[c]
        word = [(4*i*i-1+c) % p for i in range(r-j,r+2)]
        values = set(range(p))
        for x,y in zip(word[:j], word[1:j+1]):
            values = {z*(z+y)*pow(x,-1,p) % p for z in values}
        assert word[-2] == 0 and -word[-1] % p not in values
        return p, word
    return None


if __name__ == '__main__':
    for s,r,y in points(1000):
        print('curve', s, 'parameter', r, 'ordinate', y)
        for D in candidates(s,r,y):
            print('  D', D, 'witness', witness(D))
