"""Exact controls for iterated squaring defects and the prescribed base."""
from fractions import Fraction
from math import gcd, isqrt

from half_history import build as history
from locked import fixture
from moving_phase import examples
from shared_drop import build as shared


def tower(word, order=5):
    """Rows after removal of (2 P_k)^d. No denominator input."""
    row = [2*x*z-y*y for x, y, z in zip(word, word[1:], word[2:])]
    assert row and min(row) > 0
    d = 2
    for _ in range(order+1):
        for x, y, a in zip(word, word[1:], row):
            g = gcd(x, y)
            u, v = x//g, y//g
            assert u > 1 and a % g**d == 0
            assert (a//g**d + v**d) % u == 0 and abs(a) >= g**d
        yield row
        if len(row) == 1:
            break
        row = [x**d*b-a*a for x, a, b in zip(word, row, row[1:])]
        d *= 2


def centers(word, initial):
    """Integer M from arbitrary initial center, with induced rational b."""
    p, m = 1, initial
    for x, y, z in zip(word, word[1:], word[2:]):
        yield p, m, Fraction(m+p*y, 2*p*x)
        m = m*m+p*p*(2*x*z-y*y)
        p = 2*x*p*p


def enclosure(word, start=4, bits=96):
    """Enclose C_start assuming X <= C/A <= 3X through the last pair."""
    scale = 1 << bits
    lo, hi = word[-2]*scale, 3*word[-2]*scale
    for j in reversed(range(len(word)-2)):
        x, y, z = word[j:j+3]
        delta = 2*x*z-y*y
        assert delta > 0
        # Divide by A_i^2 without materializing A_i for late i.
        num = delta*scale**2
        shift = min(num.bit_length(), 1 << (start+j+1))
        floor = num >> shift
        ceil = floor + int((floor << shift) != num)
        lo = isqrt(2*x*lo*scale-ceil)
        hi = isqrt(2*x*hi*scale-floor-1)+1
    factor = Fraction(1 << (1 << start), scale)
    return lo*factor, hi*factor


def controls():
    yield 'locked', fixture()[1]
    yield 'shared', shared(263, 22)[0]
    y, _ = history(64)
    yield 'history', list(y)+[y[-2+j % 2] for j in range(65)]
    yield from examples()


if __name__ == '__main__':
    for label, word in controls():
        print(label, [len(row) for row in tower(word)])
    print('center', enclosure(list(range(9, 91))))
