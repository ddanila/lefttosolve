"""Verify square-modulus prime representatives for the A394500 cover."""

from math import isqrt, prod


def primes_up_to(limit):
    sieve = bytearray(b"\1") * (limit + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p :: p] = b"\0" * ((limit - p * p) // p + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def main():
    primes = primes_up_to(40_000_000)
    square_bases = [p for p in primes if p <= 313]
    earlier_product = 1
    small_limit = 24
    for q in square_bases:
        modulus = q * q
        seen = bytearray(modulus)
        remaining = modulus - q
        for p in primes:
            residue = p % modulus
            if residue % q and not seen[residue]:
                seen[residue] = 1
                remaining -= 1
                if remaining == 0:
                    break
        assert remaining == 0, q
        cutoff = p + modulus
        if earlier_product < cutoff:
            small_limit = max(small_limit, cutoff)
        earlier_product *= q

    for n in range(25, small_limit + 1):
        assert any(
            n > p and any((n - p) % (q * q) == 0 for q in square_bases)
            for p in primes
            if p < n
        ), n
    assert earlier_product == prod(square_bases)
    primorial = 1
    for q in primes:
        if q >= 16500:
            break
        if q > 2477:
            # log(2) > 0.69, so this bounds log(primorial) from below.
            assert 69 * (primorial.bit_length() - 1) > 90 * q, q
        primorial *= q
    print(f"Checked n through {small_limit} and every n > 24 not divisible by {earlier_product}")


if __name__ == "__main__":
    main()
