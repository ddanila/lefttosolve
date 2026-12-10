"""Exclude two disjoint shifted-prime half-covers with period below 277,200."""

from itertools import combinations
from math import gcd, isqrt

LIMIT = 277_199


def admissible_moduli(limit):
    prime = bytearray(b"\x01") * (2 * limit + 2)
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(len(prime) - 1) + 1):
        if prime[p]:
            count = (len(prime) - 1 - p * p) // p + 1
            prime[p * p :: p] = bytes(count)
    return [d for d in range(2, limit + 1) if prime[2 * d + 1]]


def minimum_forest_loss(period, pool):
    moduli = pool[:14]
    attachments = [
        [(i, period // (a * d)) for i, a in enumerate(moduli) if gcd(a, d) == 1]
        for d in pool[len(moduli):]
    ]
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
        neighbors = [set() for _ in moduli]
        skipped_edges = []
        for weight, i, j in edges:
            if ((coloring >> i) ^ (coloring >> j)) & 1:
                continue
            left, right = root(i), root(j)
            if left != right:
                parents[left] = right
                loss += weight
                neighbors[i].add(j)
                neighbors[j].add(i)
            else:
                skipped_edges.append((weight, i, j))
        # Add at most one edge that closes a triangle. Its cycle only
        # contributes when all three congruences hit the same residue.
        bonus = 0
        for weight, i, j in skipped_edges:
            for k in neighbors[i] & neighbors[j]:
                bonus = max(bonus, weight - period // (moduli[i] * moduli[j] * moduli[k]))
        loss += bonus
        # Each remaining modulus can be added as a leaf. Its best edge
        # on either side is at least the smaller of the two best weights.
        for options in attachments:
            best_by_side = [0, 0]
            for i, weight in options:
                side = (coloring >> i) & 1
                if best_by_side[side] == 0:
                    best_by_side[side] = weight
                if all(best_by_side):
                    loss += min(best_by_side)
                    break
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
        loss = minimum_forest_loss(period, pool)
        print(f"{period}: slack={slack}, forced overlap={loss}")
        if loss <= slack:
            raise SystemExit(f"period {period} survived")
    print(f"Excluded all common periods through {LIMIT}")


if __name__ == "__main__":
    main()
