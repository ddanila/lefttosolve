"""Independent integer checks for A082871. No Lean certificate data is used."""
from bisect import bisect_right
from math import comb, factorial, isqrt

LIMIT = 300_000
CUTOFF = 115_200


def require(b):
    if not b:
        raise ArithmeticError("failed independent check")


def sieve():
    flags = bytearray([1]) * (LIMIT + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(LIMIT) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((LIMIT - p*p) // p + 1)
    return flags, [p for p, flag in enumerate(flags) if flag]


def small():
    pairs = []
    for x in range(11):
        for y in range(x, 20):
            z = factorial(x) + factorial(y)
            if isqrt(z)**2 == z:
                pairs.append((x, y))
    require(pairs == [(0, 4), (0, 5), (0, 7), (1, 4), (1, 5), (1, 7), (2, 2), (4, 5)])
    print("Pairs in the small box", pairs)


def medium(ps):
    total = 0
    for x in range(11, 400):
        block = ps[bisect_right(ps, x // 2):bisect_right(ps, x)]
        q = 1
        for y in range(x, 2*x):
            require(any((q+1) % p for p in block))
            q *= y+1
            total += 1
    print("Direct prime obstruction checks", total)


def ladder(flags, ps):
    interval, last = 1, None
    for x in range(1, LIMIT + 1):
        if flags[x]:
            interval *= x
        if x % 2 == 0 and flags[x//2]:
            interval, r = divmod(interval, x//2)
            require(r == 0)
        if x >= 400:
            require(interval.bit_length() > x//2)
        i = bisect_right(ps, x//2)
        if 400 <= x < CUTOFF:
            p = ps[i]
            require(p <= x)
            gap = 2*p-1-x
            require(gap >= 0 and gap * (2*p).bit_length() + 2 <= x//2)
            last = max(last or (0, 0), (gap, x))
        if x >= 480:
            require(4 * bisect_right(ps, x) <= x)
    print("Prime product and prime count checked through", LIMIT)
    print("Largest gap below threshold and last x attaining it", last)


def long_gap(ps):
    trials = 0
    for k in (240, 241, 252, 300, 511, 512, 717, 1000, 4000, 10000):
        for n in (k*k, k*k+k, (k+1)**2-1):
            b = comb(n+k, k)
            rem = b
            for p in ps[:bisect_right(ps, 2*k)]:
                while rem % p == 0:
                    rem //= p
            require(rem > 1 and (n+k)**k < b*b)
            for x in (2*n, 2*n+1):
                require(isqrt(x//2) == k)
                e = k//4
                require(x+2*k <= 2**e)
                require(x//4+e*(2*k-1)+2 <= n)
                trials += 1
    print("Long and short argument sample inputs", trials)


def comparison(flags):
    primorial = 1
    bad = []
    for x in range(513):
        if flags[x]:
            primorial *= x
        if 10**100 * primorial**4 >= factorial(x):
            bad.append(x)
    require(max(bad) == 258)
    print("Last failure of the auxiliary comparison through 512", max(bad))


if __name__ == "__main__":
    flags, primes = sieve()
    small()
    medium(primes)
    ladder(flags, primes)
    long_gap(primes)
    comparison(flags)
