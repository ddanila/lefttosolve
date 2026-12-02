"""Enumerate squares below a factorial with bounded factorial-base digits."""

from argparse import ArgumentParser
from math import factorial, isqrt


def factor_primes(value):
    """Yield the distinct prime divisors of value."""
    divisor = 2
    while divisor * divisor <= value:
        if value % divisor == 0:
            yield divisor
            while value % divisor == 0:
                value //= divisor
        divisor += 1
    if value > 1:
        yield value


def factorial_prime_exponent(index, prime):
    exponent = 0
    while index >= prime:
        index //= prime
        exponent += index
    return exponent


def is_square_mod_prime_power(value, prime, exponent):
    valuation = 0
    while valuation < exponent and value % prime == 0:
        value //= prime
        valuation += 1
    if valuation == exponent:
        return True
    if valuation % 2:
        return False

    unit_exponent = exponent - valuation
    if prime == 2:
        return value % (2 ** min(unit_exponent, 3)) == 1
    return pow(value, (prime - 1) // 2, prime) == 1


def search(digit_bound, cutoff):
    places = []
    for index in range(1, cutoff):
        next_index = index + 1
        tests = [
            (prime, factorial_prime_exponent(next_index, prime))
            for prime in factor_primes(next_index)
        ]
        places.append((factorial(index), min(index, digit_bound), tests))

    def candidates(prefix, depth):
        if depth == len(places):
            yield prefix
            return
        weight, limit, tests = places[depth]
        for digit in range(limit + 1):
            value = prefix + digit * weight
            if all(is_square_mod_prime_power(value, p, e) for p, e in tests):
                yield from candidates(value, depth + 1)

    count = 0
    largest_root = 0
    for value in candidates(0, 0):
        count += 1
        root = isqrt(value)
        if root > largest_root and root * root == value:
            largest_root = root
    return count, largest_root


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("digit_bound", type=int)
    parser.add_argument("cutoff", type=int, help="exclusive cutoff is this number factorial")
    options = parser.parse_args()
    if options.digit_bound < 0 or options.cutoff < 2:
        parser.error("digit bound must be nonnegative and cutoff must be at least 2")
    survivors, root = search(options.digit_bound, options.cutoff)
    print(f"{survivors:,} residues survive; largest square root is {root:,}")
