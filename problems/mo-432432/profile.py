"""Recompute the profile B cutoff for Hexagon 2612.02830v1, equations in
the appendix. Pure Python. All bounds and comparisons use rational numbers.
The analytic inequalities themselves are inputs, not proved by this script.
"""
from fractions import Fraction as Q
from math import isqrt


class Box:
    """Closed rational intervals, with exact endpoint arithmetic."""
    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        assert not isinstance(lo, float) and not isinstance(hi, float)
        self.lo, self.hi = Q(lo), Q(hi)
        assert self.lo <= self.hi

    def __add__(self, b):
        b = box(b)
        return Box(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, a):
        return a + (-self)

    def __mul__(self, b):
        b = box(b)
        p = [x*y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Box(min(p), max(p))

    __rmul__ = __mul__

    def inv(self):
        assert self.lo > 0
        return Box(1/self.hi, 1/self.lo)

    def __truediv__(self, b):
        return self * box(b).inv()

    def __rtruediv__(self, a):
        return self.inv() * a

    def __str__(self):
        # Print outward decimal endpoints at 11 places.
        def fmt(i):
            return f"{'-' if i < 0 else ''}{abs(i)//10**11}.{abs(i)%10**11:011}"
        return f"[{fmt(int(self.lo*10**11//1))}, {fmt(-int(-self.hi*10**11//1))}]"


def box(x):
    return x if isinstance(x, Box) else Box(x)


def minimum(x, y):
    x, y = box(x), box(y)
    return Box(min(x.lo, y.lo), min(x.hi, y.hi))


def maximum(x, y):
    return -minimum(-x, -y)


SCALE = 10**27


def enclose(lo, hi):
    return Box(Q(lo*SCALE//1, SCALE), Q(-(-hi*SCALE//1), SCALE))


def short_log(x):
    assert 1 <= x <= 2
    t = Q(x-1, x+1)
    lo = 2*sum(t**k / k for k in range(1, 60, 2))
    return enclose(lo, lo + 2*t**61 / (61*(1-t*t)))


L2 = short_log(2)


def scalar_log(x):
    assert x > 0
    k = 0
    while x < 1:
        x *= 2
        k -= 1
    while x > 2:
        x /= 2
        k += 1
    return short_log(x) + k*L2


def log(x):
    x = box(x)
    return Box(scalar_log(x.lo).lo, scalar_log(x.hi).hi)


def F(x):
    return x * log(x)


def gamma_lower():
    # Machin's identity, both alternating tails bounded by their first term.
    def atan(n, count):
        return sum((-1)**j * Q(1, (2*j+1)*n**(2*j+1)) for j in range(count))
    pi_lower = 16*atan(5, 6) - 4*atan(239, 3)
    harmonic = Q(sum(SCALE//i for i in range(1, 10001)), SCALE)
    result = Q('2.415')
    assert result < (harmonic - log(10001) + log(2*pi_lower)).lo
    return result


# Locate the algebraic endpoints directly by integer squaring.
root = isqrt(140*SCALE**2//11)
assert 11*root**2 < 140*SCALE**2 < 11*(root+1)**2
rho = 5-Box(Q(root, SCALE), Q(root+1, SCALE))
A, B = 1+rho, 11-rho
assert 2 < A.lo < A.hi < 3 and 9 < B.lo < B.hi < 10
edges = (Box(1), A, B, Box(11))
bands = list(zip(edges, edges[1:], (1, 2, 1)))
R = sum(j*(1/u-1/v) for u, v, j in bands)
lam = (1/A-1/B)/R


def phi_upper():
    # Neighboring reciprocal intervals have one endpoint in common.
    intervals = [(1/v, 1/u, j) for u, v, j in reversed(bands)]
    gamma = gamma_lower()
    C = D = S = Box(0)
    for i, (l, h, j) in enumerate(intervals):
        C += j*j*(F(h)-F(l)-F(h-l)-(h-l)*gamma)/2
        for k, (t, u, w) in enumerate(intervals):
            if k > i:
                # The shared endpoint is symbolically identical, F(0) = 0.
                cross = 0 if k == i+1 else F(t-h)
                C -= j*w*(F(u-l)-F(t-l)-F(u-h)+cross)/2
            D += j*w*(F(h+u)-F(h+t)-F(l+u)+F(l+t))/4
            for p, q in ((2, 2), (2, 4), (2, 8), (3, 3), (3, 9)):
                overlap = maximum(0, minimum(h, u/q)-maximum(l, t/q))
                S += j*w*log(p)*overlap/2
    return (C+D+S)/(2*R) + log(12)*(1+2*lam)/8


def gain(d):
    total = Box(0)
    for u, v, j in bands:
        a = 1 if j == 1 else d
        x = minimum(v, maximum(u, 6*a))
        y = minimum(v, maximum(u, 6*(2-a)))
        total += j*(log(x*y/(u*v))/6+a*(1/x-1/y)+2*(1/y-1/v))/2
    return 12*(total-L2/6)/R


def order(x):
    for u, v, j in bands:
        if u.hi < x < v.lo:
            return j
    raise AssertionError('ambiguous frequency')


def lists(p):
    cuts = [Box(1), Box(p)]
    power = 1
    while power < 11:
        for x in edges:
            t = x/power
            if t.lo > 1 and t.hi < p:
                cuts.append(t)
            else:
                assert t.hi <= 1 or t.lo >= p
        power *= p
    cuts.sort(key=lambda t: t.lo)
    for x, y in zip(cuts, cuts[1:]):
        assert x.hi < y.lo
        z = (x.hi+y.lo)/2
        slots = []
        while z < 11:
            slots.append(order(z))
            z *= p
        yield slots, 1/x-1/y


half = Q(1, 2)


def saving(p, c, D, slots):
    r = half
    c, D = Q(c), Q(D)
    weights = [Q(1, p**i) for i in range(len(slots))]
    if 2 not in slots:
        return min(r, c)*sum(weights[1:])
    h = slots.index(2)
    pair = h+1 < len(slots) and slots[h+1] == 2

    def endpoint(a):
        y = c+a
        f = min(y, r+(y-r)/p, r+r/p) if pair else min(y, r)
        total = (D-a)*sum(w for j, w in zip(slots, weights) if j == 2)
        if h:
            total += weights[h]*f
        for i in range(1, h):
            total += weights[i]*min(r, c+min(r, a)/p**(h-i))
        for i in range(h+1, len(slots)):
            if pair and i > h+1:
                q = min(2*r, y)+(slots[i]-1)*min(2*r, a)
            else:
                q = min(r, c+p**(i-h)*a)+(slots[i]-1)*min(r, a)
            total += weights[i]*q
        return total

    return min(endpoint(Q(0)), endpoint(D))


def loss(p, c, D):
    return lam*D - sum(saving(p, c, D, j)*w for j, w in lists(p))/R


def root_upper(x, n):
    l, h = 0, SCALE
    assert 0 < x < 1
    while l+1 < h:
        m = (l+h)//2
        if Q(m, SCALE)**n < x:
            l = m
        else:
            h = m
    assert Q(l, SCALE)**n < x <= Q(h, SCALE)**n
    return Q(h, SCALE)


def verify(title, values, limits):
    limits = list(map(Q, limits.split()))
    assert len(limits) == len(values)
    for i, (x, bound) in enumerate(zip(values, limits), start=1):
        assert x.hi < bound, (title, i, str(x), bound)
    m = Box(max(x.lo for x in values), max(x.hi for x in values))
    print(title, len(values), 'bounds checked, largest', m)
    return max(limits)


def main():
    s = gain(Q(2, 3))
    low, high = gain(half), gain(Q(3, 4))
    J2, J3 = 6*Q(1, 4)/R, 6*Q(1, 6)/R
    assert (2*lam).hi < 1 and (s-1-rho*lam).lo <= 0 <= (s-1-rho*lam).hi
    phi = phi_upper()
    print('s', s, 'upper expression for Phi', phi)
    assert s.lo > Q('1.3612585') and phi.hi < Q('0.14555')

    def a(c, D):
        return loss(2, c, D)

    def d(D):
        return loss(3, 0, D)

    # In the order of the appendix. The middle gap-power range ends
    # at five, and the loss there is largest at ell = 2 as 2*lambda < 1.
    b2 = verify('p = 2', [
        48*a(Q(3, 8), 1),
        3*s+48*a(half, half),
        5*s+48*a(half, 0),
        6*s-4*low-4*J2,
        5*s+36*a(half, 0)-J2,
        s+48*a(Q(7, 16), Q(3, 2))-32*lam,
        2*s+48*a(half, 1)-16*lam,
        48*a(Q(3, 8), Q(3, 2))-24*lam,
        48*a(Q(5, 16), 2)-1-46*lam,
        48*a(0, 2)-2-44*lam,
        12*a(0, Q(3, 2))+36*a(0, Q(7, 6))-6,
    ], '-0.194 -2.163 -1.270 -1.094 -0.484 -0.850 -1.507 -0.194 -0.690 -0.308 -2.282')
    b3 = verify('p = 3', [
        12*d(half)+36*d(Q(4, 3)),
        48*d(Q(9, 8)),
        3*s-2*high+36*d(Q(4, 3))-J3,
        s+12*d(half)+36*d(2)-32*lam,
        2*s-low+36*d(Q(5, 3))-J3-16*lam,
        12*d(Q(17, 12))+36*d(Q(61, 36))-24*lam,
        12*d(half)+36*d(Q(4, 3)),
    ], '8.193 8.061 8.301 7.537 7.747 8.061 8.193')
    Y = 2**84-1
    error = 18*root_upper(Q(12, Y), 18) + 6*root_upper(Q(32, Y), 6) + Q(32, 2**84)
    assert (error+s/Y).hi < Q('0.815')
    # Even using only the coarser outward bounds in the paper suffices.
    cost = (6+b2)*L2+b3*log(3)+48*Q('0.14555')+Q('0.815')
    quotient = cost/(Q('0.3612585')*L2)
    assert quotient.hi < Q('83.65') < 84
    print('final quotient using outward bounds', quotient)


if __name__ == '__main__':
    main()
