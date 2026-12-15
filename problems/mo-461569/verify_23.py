"""Finite part of the proof for x² = 4 + 2·10^a + 3·10^b."""
from math import gcd, isqrt

from verify_gap import check, jacobi

DIVISORS = [r for r in range(1, 106) if 105 % r == 0]
SEEDS = {(0, 0), (0, 1), (1, 2), (3, 2)}


def sieve(step, rows, period, primes):
    check(period % step == 0)
    pairs = {(i, j) for a, b in rows
             for i in range(a, period, step) for j in range(b, period, step)}
    for p in primes:
        check(p > 2 and all(p % i for i in range(2, isqrt(p) + 1)))
        check(pow(10, period, p) == 1)
        squares = {i*i % p for i in range(p)}
        pairs = {(a, b) for a, b in pairs
                 if (4 + 2*pow(10, a, p) + 3*pow(10, b, p)) % p in squares}
    check({(i % (period//2), j % (period//2)) for i, j in pairs} == SEEDS)
    return pairs


def cycle(n, scale, denominator):
    m = scale * 4 * abs(n)
    u = pow(10, 32, m)
    seen = set()
    while u not in seen:
        seen.add(u)
        for r in DIVISORS:
            t = pow(u, r, m) + m
            z = denominator(t, r)
            check(z % scale == 0)
            if jacobi(n, z//scale) == -1:
                break
        else:
            raise ArithmeticError((n, scale, u))
        u = u*u % m
    return len(seen)


def linear(c, d, i):
    # After removing a common factor of 2 the modulus is t²+1.
    g = gcd(c, d)
    check(g in (1, 2))
    c, d = c//g, d//g
    scale = 4 if c == 4 else 1
    return cycle(c*c+d*d, scale, lambda t, r: d*t + (c if i*r % 4 == 1 else -c))


def quartic(i, j):
    # The only required residues are forced by 10^32 and r.
    check(pow(10, 32, 449) == pow(10, 32, 17) == pow(10, 96, 7) == 1)
    if i*j % 8 == 2:
        check(any(r*i % 8 == 3 and r*j % 8 == 6 for r in DIVISORS))
        check(jacobi(5-11, 449) == -1)
    else:
        check(i*j % 8 == 6)
        check(any(r*i % 8 == 7 and r*j % 8 == 2 and r % 3 == 0 for r in DIVISORS))
        check(jacobi(3, 7) == -1 and jacobi(8, 17) == 1)


def verify():
    base = sieve(1, [(0, 0)], 60, [7, 11, 13, 31, 37, 41, 61, 101, 211,
                                    241, 271, 2161, 3541, 9091, 9901])
    sieve(60, base, 420, [29, 43, 71, 127, 239, 281, 421, 2689])
    sieve(60, base, 960, [17, 73, 97, 137, 193, 353, 449, 641, 769, 1409, 19841, 69857])
    check(gcd(210, 480) == 30 and 210*480//30 == 32*105)
    counts = [0, 0, 0]
    for a, b in sorted(SEEDS):
        x, y = 2*10**a, 3*10**b
        for i in range(8):
            for j in range(8):
                if i%2 == j%2 == 0:
                    continue
                z = 4 + (-1)**i*x + (-1)**j*y
                if z not in (5, -1, 32):
                    cycle(z, 1, lambda t, r: t+1)
                    counts[0] += 1
                elif z == 5 and j%4 == 2:
                    quartic(i, j)
                    counts[2] += 1
                else:
                    check(i%2 == 1)
                    if j%2 == 0:
                        linear(4 + (-1)**(j//2)*y, x, i)
                    elif i%4 == j%4:
                        linear(4, x+y, i)
                    else:
                        check(x < y)
                        linear(4, y-x, j)
                    counts[1] += 1
    check(sum(counts) == 4*48)
    print("Covered all 192 residue cases. Counts by modulus degree 1, 2, 4:", counts)


if __name__ == "__main__":
    verify()
