"""Finite checks for the variable-modulus proof in README.md. Python 3.8+."""
from math import isqrt


def check(ok):
    if not ok:
        raise ArithmeticError("certificate failed")


def jacobi(a, n):
    check(n > 0 and n % 2 == 1)
    sign = 1
    while n > 1:
        a %= n
        if not a:
            return 0
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        n, a = a, n
    return sign


def sieve(step, rows, period, primes):
    check(period % step == 0)
    pairs = {(i, j) for a, b in rows
             for i in range(a, period, step) for j in range(b, period, step)}
    for p in primes:
        check(p > 2 and all(p % i for i in range(2, isqrt(p) + 1)))
        check(pow(10, period, p) == 1)
        squares = {i*i % p for i in range(p)}
        pairs = {(a, b) for a, b in pairs
                 if (pow(10, a, p) + pow(10, b, p) + 1024) % p in squares}
    check(pairs == {(3, 0), (3 + period // 2, 0), (5, 2)})
    return pairs


def cycle(c, d=0, sign=1):
    # For a linear expression c +/- d*t use the norm and reciprocity.
    numerator = c*c + d*d if d else c
    modulus = 4 * abs(numerator)
    u = pow(10, 16, modulus)
    seen = set()
    while u not in seen:
        seen.add(u)
        for r in (1, 3, 5, 15, 7, 21, 35, 105, 9, 45, 63, 315, 11, 33):
            check(3465 % r == 0)
            t = pow(u, r, modulus)
            if d:
                s = sign if r % 4 == 1 else -sign
                denominator = (d*t + s*c) % modulus
            else:
                denominator = (t + 1) % modulus
            if jacobi(numerator, denominator) == -1:
                break
        else:
            raise ArithmeticError((c, d, sign, u))
        u = u*u % modulus
    print(c, d, sign, len(seen), "states covered")


if __name__ == "__main__":
    base = sieve(2, [(1, 0)], 120, [7, 13, 31, 37, 41, 61, 73, 101, 137,
                                     211, 271, 9901, 27961])
    sieve(120, base, 360, [19, 181, 3169, 29611, 52579, 98641])
    sieve(120, base, 480, [17, 97, 353, 449, 641, 1409])
    sieve(120, base, 840, [29, 43, 71, 127, 239, 281, 421])
    sieve(120, base, 1320, [23, 67, 89, 331, 617, 661, 881, 1321, 2377])
    for c in (2023, 23, 100924, -98876, -99076):
        cycle(c)
    for s in (1, -1):
        cycle(1023, 1000, s)
        cycle(41, 40, s)
