"""Certify that four endpoint-grid candidates have an interrupting circle."""

from fractions import Fraction as Q
from math import factorial, isqrt

SCALE = 10**32


class Interval:
    def __init__(self, lo, hi=None):
        self.lo = Q(lo)
        self.hi = self.lo if hi is None else Q(hi)
        assert self.lo <= self.hi
        self.lo = Q(self.lo * SCALE // 1, SCALE)
        self.hi = Q(-(-self.hi * SCALE // 1), SCALE)

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        products = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(products), max(products))

    def __truediv__(self, other):
        assert other.lo > 0
        return self * Interval(1/other.hi, 1/other.lo)

    def sqrt(self):
        assert self.lo >= 0
        return Interval(
            Q(isqrt(self.lo * SCALE**2 // 1), SCALE),
            Q(isqrt(self.hi * SCALE**2 // 1) + 1, SCALE),
        )


def atan_reciprocal(n):
    # The alternating series brackets arctan(1/n) with consecutive sums.
    partial = sum(Q((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(32))
    return Interval(partial, partial + Q(1, 65*n**65))


PI = Interval(16)*atan_reciprocal(5) - Interval(4)*atan_reciprocal(239)


def trig(angle, starting_degree):
    # Taylor polynomial through degree 63, evaluated at the interval midpoint.
    x = (angle.lo + angle.hi)/2
    partial = sum(
        (-1)**k * x**degree / factorial(degree)
        for k, degree in enumerate(range(starting_degree, 64, 2))
    )
    error = abs(x)**64 / factorial(64) + (angle.hi - angle.lo)/2
    return Interval(partial-error, partial+error)


def circle(i, j, order):
    a, b = [PI * Interval(Q(2*k, order)) for k in (i, j)]
    x1, y1 = trig(a, 0), trig(a, 1)
    x2, y2 = trig(b, 0), trig(b, 1)
    dx, dy = x1-x2, y1-y2
    return (x1+x2)/Interval(2), (y1+y2)/Interval(2), (dx*dx+dy*dy)/Interval(4)


def check(second_index, third_index, fourth_index, blocker, order=151):
    x, y, r2 = circle(0, second_index, order)
    u, v, s2 = circle(third_index, fourth_index, order)
    a, b, t2 = circle(*blocker, order)
    dx, dy = u-x, v-y
    distance2 = dx*dx + dy*dy
    projection = (distance2+r2-s2)/Interval(2)
    height = (r2*distance2-projection*projection).sqrt()
    signs = []
    for sign in (-1, 1):
        offset = Interval(sign)*height
        px = x + (projection*dx-offset*dy)/distance2 - a
        py = y + (projection*dy+offset*dx)/distance2 - b
        power = px*px + py*py - t2
        assert power.lo > 0 or power.hi < 0
        signs.append(power.lo > 0)
    assert signs[0] != signs[1]
    print((0, second_index), (third_index, fourth_index), blocker, signs)


if __name__ == '__main__':
    check(23, 27, 53, (8, 103))
    check(23, 121, 147, (2, 32))
    check(26, 30, 53, (3, 93))
    check(26, 124, 147, (2, 35))
