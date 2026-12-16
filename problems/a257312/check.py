"""Check the first multiple of 3q of the form prime + 4."""
from math import isqrt


def primes(limit):
    sieve = bytearray([1]) * (limit + 1)
    for p in range(2, limit + 1):
        if sieve[p]:
            yield p
            if p * p <= limit:
                sieve[p*p::p] = bytes((limit - p*p) // p + 1)


divisors = list(primes(isqrt(3 * 1_000_000 * 1001)))


def isprime(n):
    for p in divisors:
        if p * p > n:
            return True
        if n % p == 0:
            return False
    return True


def multiplier(q):
    # Even k gives an even number greater than two for q >= 3.
    for k in range(1, 1002, 2):
        if isprime(3 * q * k - 4):
            return 3 * k
    raise ValueError(f"search cap exceeded at q={q}")


if __name__ == "__main__":
    rows = [(multiplier(q), q) for q in primes(1_000_000) if q > 2]
    print(len(rows), "odd primes")
    print("maximum multiplier and witness", max(rows))
    print("exceptions (q, multiplier)", [(q, m) for m, q in rows if m > q])
