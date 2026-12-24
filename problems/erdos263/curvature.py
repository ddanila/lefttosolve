"""Exact signed curvature checks for finite windows and height-only controls."""
from collections import Counter
from fractions import Fraction
from math import gcd

from decisive import count
from defect_tower import controls
from singleton import determinant


def defect(x, y, z, w):
    return x*x*(2*y*w-z*z)-(2*x*z-y*y)**2


def local(x, y, z, w):
    """Check signs, expansion and the finite rounding criterion."""
    d, e, h = y-x, z-2*y+x, w-3*z+3*y-x
    f = defect(x, y, z, w)
    assert f == (2*x*x*y*h-6*x*x*d*e-5*x*x*e*e+4*x*d**3+4*x*e*d*d-d**4)
    if f > 0 and d >= 0 and 4*d**3+6*x*abs(e)*d+4*abs(e)*d*d <= 2*x*x:
        assert h >= 0
    if d > 0 and d*d <= x and x*z < y*y:
        assert z-y <= d
    return f


def audit(word):
    """Check every prefix cost by telescoping in the rationals."""
    r = [Fraction(y, x) for x, y in zip(word, word[1:])]
    delta = [v-u for u, v in zip(r, r[1:])]
    slope = [v*v-u*u for u, v in zip(r, r[1:])]
    signed = energy = debt = 0
    signs = []
    for i in range(len(word)-3):
        x, y, z, w = word[i:i+4]
        f = local(x, y, z, w)
        signs.append((f > 0)-(f < 0))
        c = Fraction(f, x*x*y*y)
        a, b = delta[i:i+2]
        assert c == 2*r[i+1]*(b-a)-a*a
        if c > 0:
            assert b > a
        if c < 0 and r[i] <= 2*r[i+1]:
            assert b/r[i+1] < a/r[i]
        signed += c
        energy += 3*a*a
        debt += max(0, -c)
        assert signed+energy == slope[i+1]-slope[0]+delta[0]**2-b*b
        if slope[i+1] <= slope[0]:
            assert energy+b*b <= delta[0]**2+debt
    return signs


def reversals(word, signs):
    for i, (a, b) in enumerate(zip(signs, signs[1:])):
        if a*b < 0:
            block = word[i:i+5]
            gs = [gcd(x, y) for x, y in zip(block, block[1:])]
            yield determinant(block) == 0, len(set(gs)) == 1


def census():
    """Count terminal events, weighted by initial scale and seed multiplicity."""
    results = Counter()

    def visit(word, first, last, step, weight):
        if len(word) < 5:
            return
        block = word[-5:]
        signs = audit(block)
        assert 0 not in signs
        for flat, clean in reversals(block, signs):
            results[flat, clean] += weight*((last-first)//step+1)

    count(4, 8, observe=visit)
    return results


def staircase(size):
    """Synthetic integer heights with growing piecewise constant second difference."""
    x, d = 10, 30
    for n in range(1, size+1):
        yield x
        x, d = x+d, d+20+n.bit_length()-1


if __name__ == '__main__':
    print('start 4 (zero determinant, constant gcd)', census())
    stats = Counter()
    for label, word in controls():
        signs = audit(word)
        stats.update(reversals(word, signs))
    print('height controls', stats)
    word = list(staircase(65536))
    print('staircase positive', all(local(*u) > 0 for u in
                                     zip(word, word[1:], word[2:], word[3:])))
