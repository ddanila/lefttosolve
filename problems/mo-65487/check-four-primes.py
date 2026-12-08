"""Exact interval audit for four distinct odd primes other than 3."""

from fractions import Fraction
from math import isqrt, prod


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def geometric(p, exponent=None):
    if exponent is None:
        return Fraction(p, p - 1)
    power = p ** (2 * exponent)
    return Fraction(p * power - 1, (p - 1) * power)


def difference(primes, exponents):
    normalized = 2 * prod(geometric(p, a) for p, a in zip(primes, exponents))
    remainder = 0 if None in exponents else Fraction(
        3, prod(p ** (2 * a) for p, a in zip(primes, exponents))
    )
    return normalized - 3 - remainder


def exclude_exponents(primes, lower, upper):
    pending = [(lower, upper)]
    leaves = 0
    while pending:
        lo, hi = pending.pop()
        minimum = difference(primes, lo)
        maximum = difference(primes, hi)
        if minimum > 0 or maximum < 0 or (maximum == 0 and None in hi):
            leaves += 1
            continue
        open_axes = [index for index, exponent in enumerate(hi) if exponent is None]
        if not open_axes or max(lo) > 10:
            raise AssertionError((primes, lo, hi, minimum, maximum))

        # Fix the current exponent, or raise its lower bound by one.
        index = max(
            open_axes,
            key=lambda i: geometric(primes[i]) - geometric(primes[i], lo[i]),
        )
        fixed = list(hi)
        fixed[index] = lo[index]
        raised = list(lo)
        raised[index] += 1
        pending.extend(((lo, tuple(fixed)), (tuple(raised), hi)))
    return leaves


def main():
    threshold = Fraction(3, 2)
    assert prod(map(geometric, (7, 11, 13, 17))) < threshold
    assert prod(map(geometric, (5, 17, 19, 23))) < threshold

    supports = leaves = 0
    for q in (7, 11, 13):
        r = q + 1
        while geometric(5) * geometric(q) * geometric(r) ** 2 > threshold:
            if prime(r):
                partial = (5, q, r)
                upper_product = prod(map(geometric, partial))
                fixed_five = q == 7 and r in (29, 31)
                if difference(partial, (1, 1, 1)) <= 0:
                    if fixed_five:
                        assert difference(partial, (2, 1, 1)) > 0
                        upper_product = geometric(5, 1) * geometric(q) * geometric(r)
                    assert upper_product < threshold, partial
                    cap = threshold / (threshold - upper_product)
                    for t in range(r + 1, int(cap) + 1):
                        if prime(t):
                            supports += 1
                            upper = (1 if fixed_five else None, None, None, None)
                            leaves += exclude_exponents((*partial, t), (1, 1, 1, 1), upper)
            r += 1

    assert (supports, leaves) == (558, 1449)
    print(f'Excluded {supports} supports in {leaves} exact exponent intervals.')


if __name__ == '__main__':
    main()
