"""Test the sufficient bound in Crossing.lean by exact sieving."""
from math import isqrt

LIMIT = 1_000_000


def sieve(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = b'\0\0'
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((limit - p*p) // p + 1)
    return prime


def check():
    # Extend the sieve as needed. For a prime q > 3, p = 3qk - 8
    # cannot be 2, so only odd multipliers k matter.
    prime = sieve(LIMIT)
    qs = [q for q in range(5, LIMIT + 1) if prime[q]]
    exceptions = []
    remaining = qs
    k = 1
    while remaining:
        limit = 3 * remaining[-1] * k - 8
        if limit >= len(prime):
            prime = sieve(2 * limit)
        later = []
        for q in remaining:
            if 3 * k > q:
                exceptions.append(q)
            elif not prime[3 * q * k - 8]:
                later.append(q)
        if not later:
            print('last round', k, 'moduli', remaining)
        remaining = later
        k += 2
    print(len(qs), 'primes checked, exceptions', sorted(exceptions))


if __name__ == '__main__':
    check()
