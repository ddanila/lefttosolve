"""Exclude two disjoint shifted-prime half-covers with period below 332,640."""

from itertools import combinations
from math import gcd, isqrt, lcm

LIMIT = 332_639


def admissible_moduli(limit):
    prime = bytearray(b"\x01") * (2 * limit + 2)
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(len(prime) - 1) + 1):
        if prime[p]:
            count = (len(prime) - 1 - p * p) // p + 1
            prime[p * p :: p] = bytes(count)
    return [d for d in range(2, limit + 1) if prime[2 * d + 1]]


def predecessor_bounds(period, pool, core_size):
    bounds = []
    for j, d in enumerate(pool):
        predecessors = [
            (i, a) for i, a in enumerate(pool[:min(j, core_size)]) if gcd(a, d) == 1
        ]
        single = [(period // (a * d), 1 << i) for i, a in predecessors]
        pairs = [
            (period // (a * d) + period // (b * d) - period // lcm(a, b, d),
             (1 << i) | (1 << k))
            for (i, a), (k, b) in combinations(predecessors, 2)
        ]
        bounds.append(sorted(single + pairs, reverse=True))
    return bounds


def best_overlap(choices, side):
    return next((weight for weight, members in choices if members & side == members), 0)


def minimum_overlap(period, pool):
    core_size = min(14, len(pool))
    bounds = predecessor_bounds(period, pool, core_size)
    best = period * len(pool)
    # The last core modulus can be fixed on one side by exchange symmetry.
    for coloring in range(1 << (core_size - 1)):
        loss = 0
        for j, choices in enumerate(bounds):
            if j < core_size:
                side = coloring if coloring & (1 << j) else ~coloring
                loss += best_overlap(choices, side)
            else:
                loss += min(best_overlap(choices, coloring), best_overlap(choices, ~coloring))
        best = min(best, loss)
    return best


def main():
    moduli = admissible_moduli(LIMIT)
    mass = [0] * (LIMIT + 1)
    for d in moduli:
        for weight, period in enumerate(range(d, LIMIT + 1, d), 1):
            mass[period] += weight
    for period in range(1, LIMIT + 1):
        slack = mass[period] - 2 * period
        if slack < 0:
            continue
        pool = [d for d in moduli if period % d == 0]
        loss = minimum_overlap(period, pool)
        print(f"{period}: slack={slack}, forced overlap={loss}")
        if loss <= slack:
            raise SystemExit(f"period {period} survived")
    print(f"Excluded all common periods through {LIMIT}")


if __name__ == "__main__":
    main()
