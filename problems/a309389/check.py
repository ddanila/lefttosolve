"""Check prime fixed points in the triangular-divisor sequence."""
import argparse
from math import isqrt


def prime_factors_table(limit):
    smallest = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if smallest[p] == p:
            for multiple in range(p * p, limit + 1, p):
                if smallest[multiple] == multiple:
                    smallest[multiple] = p
    return smallest


def divisors(n, smallest):
    result = [1]
    while n > 1:
        p = smallest[n]
        powers = []
        power = 1
        while n % p == 0:
            n //= p
            power *= p
            powers.append(power)
        result += [d * power for d in result for power in powers]
    return result


def triangular_divisors(limit, smallest):
    rows = [[], []]
    for n in range(2, limit + 1):
        left, right = (n, (n - 1) // 2) if n % 2 else (n // 2, n - 1)
        rows.append(sorted(x * y for x in divisors(left, smallest)
                           for y in divisors(right, smallest)))
    return rows


def first_miss(p, rows, smallest):
    used = {1, p}
    for n in range(3, len(rows)):
        ordinary = next((d for d in rows[n] if d not in used), None)
        scaled = next((p * d for d in rows[n] if p * d not in used), None)
        value = min(d for d in (ordinary, scaled) if d is not None)
        if n % 2 and smallest[n] == n and n != p and value != n:
            if value % p or value <= (n - 1) // 2:
                raise ValueError(f"unexpected obstruction at {p}, {n}, {value}")
            return n, value
        used.add(value)
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    parser.add_argument("primes", type=int, nargs="+")
    args = parser.parse_args()
    if args.limit < 3 or min(args.primes) < 3:
        parser.error("limit and scaling primes must be at least 3")
    smallest = prime_factors_table(max(args.limit, *args.primes))
    rows = triangular_divisors(args.limit, smallest)
    for p in args.primes:
        if p % 2 == 0 or smallest[p] != p:
            parser.error(f"{p} is not an odd prime")
        print(p, first_miss(p, rows, smallest), flush=True)
