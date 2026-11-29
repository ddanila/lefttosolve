"""Search extra ternary lengths using Cunningham factors and FLINT primality proofs."""

import argparse
from bisect import bisect_right
from functools import cache
from math import isqrt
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


def counterexample(length, repunit, factors):
    cut = len(factors) // 2
    right = sorted(divisors(factors[cut:]))
    modulus = 3**10
    suffixes = allowed_suffixes(repunit % modulus, modulus)
    right_residues = [b % modulus for b in right]
    lower = isqrt(repunit // 6)
    upper = isqrt((repunit - 1) // 4)
    square_min = 3 ** (length - 1)
    for a in divisors(factors[:cut]):
        a_residue = a % modulus
        first = bisect_right(right, lower // a)
        last = bisect_right(right, upper // a)
        for i in range(first, last):
            if not suffixes[a_residue * right_residues[i] % modulus]:
                continue
            d = a * right[i]
            e = repunit // d
            if (e - d) % 2:
                continue
            x = (e - d) // 2
            square = x * x
            if not square_min <= square < 3 * square_min:
                continue
            if not has_digit_two(square):
                return x, (e + d) // 2
    return None


@cache
def proved_prime(p):
    return bool(fmpz(p).is_prime())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    parser.add_argument("--factor", action="append", default=[], type=int)
    args = parser.parse_args()
    if not 1 <= args.first <= args.last <= 900:
        parser.error("require 1 <= first <= last <= 900")
    pool = table_factors(args.table)
    for factor in args.factor:
        if factor < 2 or not proved_prime(factor):
            parser.error("--factor must be a prime")
        pool.add(factor)
    pool = supplement(pool, args.last)
    gaps = []
    for length in range(args.first, args.last + 1):
        repunit = (3**length - 1) // 2
        factors = split(repunit, pool)
        if factors is None or not all(proved_prime(p) for p, _ in factors):
            gaps.append(length)
            continue
        witness = counterexample(length, repunit, factors)
        if witness is not None:
            raise SystemExit(f"Counterexample at length {length}, roots {witness}")
        if length % 25 == 0:
            print(f"Processed through length {length}", flush=True)
    print(f"Excluded {args.last - args.first + 1 - len(gaps)} lengths.")
    print("Unresolved lengths:", gaps)


if __name__ == "__main__":
    main()
