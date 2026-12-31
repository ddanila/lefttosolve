"""Independent finite check of MO 432432. Python 3, standard library only."""
import math
from collections import Counter


def primes(limit):
    flag = bytearray(b'\1') * (limit + 1)
    for p in range(2, limit + 1):
        if flag[p]:
            flag[p*p::p] = bytes(len(range(p*p, limit + 1, p)))
            yield p


def check(limit):
    small = list(primes(420000))
    # e >= 2 is 2a or 2a+3. Generate all products a^2 b^3, allowing repeats.
    q = set()
    for b in range(1, math.isqrt(3 * (limit + 1)) + 1):
        cube = b**3
        if cube > 3 * (limit + 1):
            break
        for a in range(1, math.isqrt(3 * (limit + 1) // cube) + 1):
            m = a*a*cube
            if m <= limit + 1:
                q.add(m)
            if m % 3 == 0:
                q.add(m // 3)
    # Deterministic trial division. An untested cofactor < p^3 has at
    # most two prime factors with multiplicity. For it to be powerful it
    # must therefore be one or a perfect square.
    def powerful(y):
        if y in (0, 1):
            return True
        for p in small:
            if y < p**3:
                return y == math.isqrt(y)**2
            if y % p == 0:
                y //= p
                if y % p:
                    return False
                while y % p == 0:
                    y //= p
        raise AssertionError('trial division bound')

    # Only the prime 3 can divide both factors. In that case the
    # second factor has exact order 1, so drop it once.
    candidates = sorted({s*t-1 for t in q for s in (-1, 1) if abs(s*t-1) <= limit} | {-1})
    signs = Counter()
    ans = []
    for z in candidates:
        n = z*z-z+1
        assert n > 0
        if (z+1) % 3 == 0:
            assert n % 9 == 3
            n //= 3
        assert math.gcd(n, z+1) == 1
        signs[z >= 0] += 1
        if powerful(n):
            ans.append(z)
    print(limit, 'negative', signs[False], 'nonnegative', signs[True], ans)
    assert ans == [-1, 0, 2, 23]


if __name__ == '__main__':
    check(2**28-1)
