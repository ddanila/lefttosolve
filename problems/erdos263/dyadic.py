"""Exact signed displacements, cancellation and CRT controls for Erdős 263(i)."""
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path

from fixed import combine
from test_reduced import block


def order2(x):
    return (abs(x) & -abs(x)).bit_length()-1 if x else None


def trace(u, v, start, steps):
    """Continue a fixed centered seed. Yield the signed integers before every step."""
    assert 0 < u <= v and gcd(u, v) == 1
    A, L, initial = 1 << (1 << start), v, u
    G = F = 1
    gain = Fraction(1)
    windows = []
    for i in range(steps):
        b = 1+(2*v+u)//(2*u)
        E, c = v-A*u, b-A
        raw = b*u-v
        g, f = gcd(raw, b*v), gcd(b, L)
        x, y = raw//g, b*v//g
        future = y-A*A*x
        assert g*x == c*u-E
        assert g*future == A*A*(u-g*x)+A*(E+c*u)+c*E
        assert f*f % g == 0
        newL = L//f*b
        M, N = L//v, newL//y
        assert M*v == L and N*y == newL and N*f == M*g
        G *= g
        F *= f
        gain *= Fraction(raw, u)
        assert G*x == gain*initial == F*N*x
        assert G*F*N*x*x == gain**2*initial**2
        windows.append((A, E, 1, 1))
        for j, (mod, origin, left, right) in enumerate(windows):
            left, right = left*g % mod, right*(c % mod) % mod
            assert left*(future % mod) % mod == right*(origin % mod) % mod
            windows[j] = mod, origin, left, right
        yield dict(i=i, u=u, v=v, A=A, b=b, E=E, c=c, g=g, f=f, M=M, x=x,
                   power_loss=(y % v != 0), v2=order2(v), b2=order2(b),
                   e2=order2(E), gain=gain, cost=G*F)
        u, v, L, A = x, y, newL, A*A


def forced(start, p, x):
    """Force an exact p² cancellation as close to the dyadic scale as possible."""
    assert p >= 2 and x > 2 and gcd(p, x) == 1
    A, g = 1 << (1 << start), p*p
    u = g*x-1
    b = isqrt(A*A*g*x//u)
    b += (-b) % p
    while gcd(b, x) != 1 or (b//p) % p == 0:
        b += p
    v = b*u-g*x
    assert 2*(g*x-u) < u and gcd(u, v) == 1
    return u, v


def guards(J, width):
    """Find a residue t excluding every coprime crossing of [t+1,t+width-1].

    For a jump d, starts t-h have 0<=h<=d-width. Each must share a
    prime with d. Enumerate one period of this finite condition.
    """
    from math import lcm
    assert 1 <= width <= J
    period, candidates = 1, [0]
    for d in range(J, width-1, -1):
        next_period = lcm(period, d)
        candidates = [t for r in candidates for t in range(r, next_period, period)
                      if all(gcd(t-h, d) > 1 for h in range(d-width+1))]
        period = next_period
        if not candidates:
            return None
    return min(candidates)


def witnesses():
    root = Path(__file__).with_name('fixed-results')
    peaks = combine(100000, [root/f'{i}.txt' for i in range(1, 9)])[2]
    for n, (depth, u, v) in enumerate(peaks):
        yield n, u, v, list(trace(u, v, n, depth))


def families():
    for n in (7, 8, 9):
        for d in (1, 2, 4, 8):
            length = n-1
            u = 16*d+1
            _, v, _, _ = next(block(n, length, u, d, d))
            yield 'grid', n, d, list(trace(u, v, n, length))
        for p in (2, 3, 5, 7, 11):
            u, v = forced(n, p, 17)
            yield 'loss', n, p, list(trace(u, v, n, 6))


if __name__ == '__main__':
    for n, u, v, rows in witnesses():
        print('seed', n, u, v, len(rows), 'losses', sum(r['g'] > 1 for r in rows),
              'v2 max', max(r['v2'] for r in rows), 'final cost', rows[-1]['cost'])
    for kind, n, d, rows in families():
        print(kind, n, d, 'first g', rows[0]['g'], 'steps', len(rows),
              'losses', sum(r['g'] > 1 for r in rows), 'final M before last step', rows[-1]['M'])
    print('jump, width, residue')
    for J in range(2, 33):
        for width in range(max(1, J-4), J+1):
            t = guards(J, width)
            if t is not None:
                print(J, width, t)
                break
