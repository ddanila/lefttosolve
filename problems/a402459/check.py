"""Search extra ternary lengths using Cunningham factors and FLINT primality proofs."""

import argparse
from bisect import bisect_right
from ctypes import CDLL, POINTER, c_size_t, c_uint8, c_uint32
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import re

from flint import fmpz


def table_factors(path):
    source = path.read_text(encoding="latin1")
    table = source[source.index("    Table 3- "):source.index("    Table 5- ")]
    table = re.sub(r"\\\n[ \t]+", "", table)
    table = re.sub(r"\([^)]*\)", "", table)
    table = re.sub(r"^\s*[0-9]+\s+", "", table, flags=re.M)
    candidates = set(map(int, re.findall(r"(?<![A-Za-z0-9])[0-9]{2,}(?![A-Za-z0-9])", table)))
    return {2, *(p for p in candidates if fmpz(p).is_probable_prime())}


def split(value, pool):
    factors = []
    for p in pool:
        if p > value:
            break
        multiplicity = 0
        while value % p == 0:
            value //= p
            multiplicity += 1
        if multiplicity:
            factors.append((p, multiplicity))
    if value > 1:
        if not fmpz(value).is_probable_prime():
            return None
        factors.append((value, 1))
    return factors


def supplement(pool, end):
    # Recover unnamed prime cofactors, including those inherited by later rows.
    for exponent in range(1, end + 1):
        power = 3**exponent
        for value in (power - 1, power + 1):
            factors = split(value, sorted(pool))
            if factors is not None:
                pool.update(p for p, _ in factors)
    return sorted(pool)


def divisors(factors):
    result = [1]
    for p, e in factors:
        result = [d * p**i for d in result for i in range(e + 1)]
    return result


def has_digit_two(value):
    while value:
        if value % 3 == 2:
            return True
        value //= 3
    return False


@cache
def allowed_suffixes(remainder, modulus):
    inverse_two = pow(2, -1, modulus)
    result = bytearray(modulus)
    for d in range(1, modulus):
        if d % 3:
            x = (remainder * pow(d, -1, modulus) - d) * inverse_two % modulus
            result[d] = not has_digit_two(x * x % modulus)
    return result


def native_scanner(path):
    scan = CDLL(str(path.resolve())).surviving_indices
    words = POINTER(c_uint32)
    scan.argtypes = [
        c_uint32, c_uint32, words, words, POINTER(c_uint8),
        c_size_t, c_size_t, words,
    ]
    scan.restype = c_size_t
    return scan


def window_divisors(repunit, factors, scanner):
    cut = len(factors) // 2
    right = sorted(divisors(factors[cut:]))
    # A length-L ternary square without a 2 lies between 3^(L-1) and R.
    # With x = (R/d - d)/2, these two inequalities bound d monotonically.
    min_root = isqrt((2 * repunit + 1) // 3 - 1) + 1
    max_root = isqrt(repunit)
    lower = isqrt(max_root * max_root + repunit - 1) - max_root
    upper = isqrt(min_root * min_root + repunit) - min_root
    if scanner is None:
        modulus = 3**10
        suffixes = allowed_suffixes(repunit % modulus, modulus)
        right_residues = [b % modulus for b in right]
    else:
        modulus = 3**20
        right_product = prod(p**e for p, e in factors[cut:])
        left_product = repunit // right_product
        right_words = c_uint32 * len(right)
        right_residues = right_words(*(b % modulus for b in right))
        right_complements = right_words(*(right_product // b % modulus for b in right))
        digit_ok = (c_uint8 * (3**10))(*(not has_digit_two(i) for i in range(3**10)))
        matches = right_words()
    for a in divisors(factors[:cut]):
        a_residue = a % modulus
        first = bisect_right(right, lower // a)
        last = bisect_right(right, upper // a)
        if scanner is None:
            indices = (
                i for i in range(first, last)
                if suffixes[a_residue * right_residues[i] % modulus]
            )
        else:
            count = scanner(a_residue, left_product // a % modulus, right_residues,
                            right_complements, digit_ok, first, last, matches)
            indices = (matches[j] for j in range(count))
        for i in indices:
            yield a * right[i]


def counterexample(length, repunit, factors, scanner=None):
    square_min = 3 ** (length - 1)
    for d in window_divisors(repunit, factors, scanner):
        e = repunit // d
        if (e - d) % 2:
            continue
        x = (e - d) // 2
        square = x * x
        if square_min <= square < 3 * square_min and not has_digit_two(square):
            return x, (e + d) // 2
    return None


@cache
def proved_prime(p):
    return bool(fmpz(p).is_prime())


def prove_with_pool(candidate, pool):
    """Try Pocklington using the known small prime factors of candidate - 1."""
    remaining = candidate - 1
    proven_product = 1
    witness_limit = isqrt(candidate)

    @cache
    def passes_fermat(base):
        return pow(base, candidate - 1, candidate) == 1

    for prime in pool:
        if prime.bit_length() > 64 or prime > remaining:
            break
        power = 1
        while remaining % prime == 0:
            power *= prime
            remaining //= prime
        if power == 1 or not proved_prime(prime):
            continue
        if any(
            passes_fermat(base) and gcd(pow(base, (candidate - 1) // prime, candidate) - 1, candidate) == 1
            for base in range(2, 32)
        ):
            proven_product *= power
            if proven_product > witness_limit:
                return True
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    parser.add_argument("--factor", action="append", default=[], type=int)
    parser.add_argument("--native", type=Path)
    args = parser.parse_args()
    if not 1 <= args.first <= args.last <= 900:
        parser.error("require 1 <= first <= last <= 900")
    pool = table_factors(args.table)
    for factor in args.factor:
        if factor < 2 or not proved_prime(factor):
            parser.error("--factor must be a prime")
        pool.add(factor)
    pool = supplement(pool, args.last)
    scanner = native_scanner(args.native) if args.native else None
    @cache
    def prove_factor(prime):
        return (prime.bit_length() > 64 and prove_with_pool(prime, pool)) or proved_prime(prime)

    gaps = []
    for length in range(args.first, args.last + 1):
        repunit = (3**length - 1) // 2
        factors = split(repunit, pool)
        if factors is None or not all(prove_factor(p) for p, _ in factors):
            gaps.append(length)
            continue
        witness = counterexample(length, repunit, factors, scanner)
        if witness is not None:
            raise SystemExit(f"Counterexample at length {length}, roots {witness}")
        if length % 25 == 0:
            print(f"Processed through length {length}", flush=True)
    print(f"Excluded {args.last - args.first + 1 - len(gaps)} lengths.")
    print("Unresolved lengths:", gaps)


if __name__ == "__main__":
    main()
