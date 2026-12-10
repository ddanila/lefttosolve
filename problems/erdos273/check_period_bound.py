"""Exclude two disjoint shifted-prime half-covers with period at most 100,000."""

from itertools import combinations
from math import gcd, isqrt

LIMIT = 100_000


def admissible_moduli(limit):
    prime = bytearray(b"\x01") * (2 * limit + 2)
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(len(prime) - 1) + 1):
        if prime[p]:
            count = (len(prime) - 1 - p * p) // p + 1
            prime[p * p :: p] = bytes(count)
    return [d for d in range(2, limit + 1) if prime[2 * d + 1]]


def minimum_forest_loss(period, moduli):
    # Coprime congruences meet in exactly period/(a*b) residues.
    edges = sorted(
        ((period // (a * b), i, j)
         for (i, a), (j, b) in combinations(enumerate(moduli), 2)
         if gcd(a, b) == 1),
        reverse=True,
    )
    best = period * len(moduli)
    # The last vertex can be fixed on one side by exchange symmetry.
    for coloring in range(1 << (len(moduli) - 1)):
        parents = list(range(len(moduli)))

        def root(vertex):
            while parents[vertex] != vertex:
                vertex = parents[vertex]
            return vertex

        loss = 0
        for weight, i, j in edges:
            if ((coloring >> i) ^ (coloring >> j)) & 1:
                continue
            left, right = root(i), root(j)
            if left != right:
                parents[left] = right
                loss += weight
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
        loss = minimum_forest_loss(period, pool[:14])
        print(f"{period}: slack={slack}, forced overlap={loss}")
        if loss <= slack:
            raise SystemExit(f"period {period} survived")
    print(f"Excluded all common periods through {LIMIT}")


if __name__ == "__main__":
    main()
