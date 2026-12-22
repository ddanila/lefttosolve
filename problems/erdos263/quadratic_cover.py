"""Finite certificates for dyadic quadratic height profiles in Erdős 263(i)."""
from math import isqrt

PRIMES = (3, 5, 7, 13, 241)
PERIOD = 24


def height(sign, k, i):
    return (1 << k)*(4*i*i-1)+sign


def witness(sign, k):
    """Work backward from the forced denominator residue at a root."""
    for p in PRIMES:
        a = [height(sign, k, i) % p for i in range(p)]
        for r in range(p):
            if a[r] or not a[(r+1) % p]:
                continue
            targets = {-a[(r+1) % p] % p}
            for j in range(1, 6):
                i = (r-j) % p
                if not a[i]:
                    break
                products = {t*a[i] % p for t in targets}
                targets = {z for z in range(p)
                           if z*(z+a[(i+1) % p]) % p in products}
                if not targets:
                    return p, r, j
    raise ValueError((sign, k))


def verify(sign, k, p, r, j):
    """Independently propagate every possible starting denominator forward."""
    if p not in PRIMES or any(p % d == 0 for d in range(2, isqrt(p)+1)):
        return False
    if pow(2, PERIOD, p) != 1 or not 1 <= j <= 5 or not 0 <= r < p:
        return False
    word = [height(sign, k, i) % p for i in range(r-j, r+2)]
    if not all(word[:j]) or word[j] or not word[-1]:
        return False
    for z in range(p):
        for x, y in zip(word[:j], word[1:j+1]):
            b = (z+y)*pow(x, -1, p) % p
            z = b*z % p
        if (z+word[-1]) % p == 0:
            return False
    return True


if __name__ == '__main__':
    for s in (1, -1):
        for k in range(PERIOD):
            w = witness(s, k)
            if not verify(s, k, *w):
                raise ValueError((s, k, w))
            print(s, k, *w)
