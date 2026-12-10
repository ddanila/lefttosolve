"""Reproduce the signed reciprocal bounds used in the Chebyshev screen."""

from itertools import accumulate, islice
from math import isqrt


SCALE = 10**14
LIMIT = 30_000_000


def sieve(limit):
    flags = bytearray(b"\1") * (limit + 1)
    flags[:2] = b"\0\0"
    for prime in range(2, isqrt(limit) + 1):
        if flags[prime]:
            start = prime**2
            flags[start::prime] = bytes((limit - start) // prime + 1)
    return flags


def prefixes(flags, modulus, residue, length, *, sign=None):
    """Upper bound class prefixes after deleting the larger ends of disjoint pairs."""
    used = set()
    deleted = set()
    if sign is not None:
        for small in range(residue, 5000, modulus):
            if small < 5 or not flags[small] or small in used:
                continue
            for large in range(2 * small + sign, len(flags), 2 * small):
                if large % modulus == residue and flags[large] and large not in used:
                    used.update((small, large))
                    deleted.add(large)
                    break
    eligible = (
        prime for prime in range(residue, len(flags), modulus)
        if prime >= 5 and flags[prime] and prime not in deleted
    )
    sums = list(accumulate((SCALE + prime - 1) // prime for prime in islice(eligible, length)))
    assert len(sums) == length
    return sums


def check_product_congruence(modulus):
    """Check the binomial simplification for all residue classes involved."""
    square = modulus**2
    for n in range(modulus - 1, square, modulus):
        for count in range(1, square + 1):
            product = pow(-n, count - 1, square)
            for signed_integer in range(square):
                assert ((product - (2 + signed_integer * n - count)) % square == 0) == (
                    (signed_integer + count - 1) % square == 0
                )


def main():
    flags = sieve(LIMIT)
    positive = prefixes(flags, 12, 11, 300_000)
    negative = prefixes(flags, 12, 1, 300_000)
    assert 1155 * max(positive[-1], negative[-1]) < 1154 * SCALE

    positive_four = prefixes(flags, 4, 3, 630_000, sign=1)
    negative_four = prefixes(flags, 4, 1, 630_000, sign=-1)
    assert max(positive_four[453_191], negative_four[453_191]) + 1 < SCALE
    assert positive_four[-1] < SCALE and negative_four[-1] + 1 < 2 * SCALE

    negative_three = prefixes(flags, 12, 1, 7520, sign=-1)
    assert 3 * positive[7519] < 2 * SCALE
    assert 1155 * negative_three[-1] < 1154 * SCALE
    assert 3 * 1155 * negative_three[7199] < (1155 - 3) * SCALE
    for count in range(7217, 7521, 16):
        assert 3 * (negative_three[count - 2] + 1) < SCALE

    positive_mod_three = prefixes(flags, 3, 2, 630_000, sign=1)
    negative_mod_three = prefixes(flags, 3, 1, 630_000, sign=-1)
    assert positive_mod_three[-1] == 96959678444592
    assert negative_mod_three[-1] == 86471965355379
    assert 1155 * max(positive_mod_three[-1], negative_mod_three[-1]) < 1154 * SCALE

    check_product_congruence(3)
    check_product_congruence(4)
    check_product_congruence(12)
    print("Verified the rounded reciprocal bounds and product identities modulo 9, 16 and 144.")


if __name__ == "__main__":
    main()
