"""Exclude two disjoint shifted-prime half-covers with period below 720,720."""

from itertools import combinations
from math import gcd, isqrt, lcm

LIMIT = 720_719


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


def weighted_exclusion(period, pool):
    core_size = min(14, len(pool))
    bounds = predecessor_bounds(period, pool, core_size)
    masses = [period // d for d in pool]
    weights = (16, 0, 32, *range(1, 16), *range(17, 32))
    # The last core modulus can be fixed on one side by exchange symmetry.
    for coloring in range(1 << (core_size - 1)):
        fixed = [0, 0]
        optional = []
        for j, choices in enumerate(bounds):
            mass = masses[j]
            if j < core_size:
                side = (coloring >> j) & 1
                fixed[side] += mass - best_overlap(choices, coloring if side else ~coloring)
            else:
                optional.append((
                    mass - best_overlap(choices, ~coloring),
                    mass - best_overlap(choices, coloring),
                ))
        # Both sides must cover period residues. A weighted sum below
        # 32*period excludes the labeling even if every optional modulus
        # is credited to its best side for this choice of weights.
        for right in weights:
            left = 32 - right
            capacity = left * fixed[0] + right * fixed[1] + sum(
                max(left * a, right * b) for a, b in optional
            )
            if capacity < 32 * period:
                break
        else:
            return False
    return True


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
        if not weighted_exclusion(period, pool):
            raise SystemExit(f"period {period} survived")
    print(f"Excluded all common periods through {LIMIT}")


if __name__ == "__main__":
    main()
