"""Count A263992 witnesses by which successor supplies primality."""

from math import isqrt

import numpy as np


def counts(limit):
    prime = np.ones(limit + 2, dtype=bool)
    prime[:2] = False
    phi = np.arange(limit + 2, dtype=np.int64)
    for p in range(2, limit + 2):
        if prime[p]:
            prime[p * p :: p] = False
            phi[p::p] -= phi[p::p] // p

    norms = np.zeros(limit + 1, dtype=np.int64)
    restricted = np.zeros_like(norms)
    for y in range(isqrt(limit // 2) + 1):
        offset = 2 * y * y
        indices = np.arange(isqrt(limit - offset) + 1) ** 2 + offset
        norms[indices] += 1
        if prime[y + 1]:
            restricted[indices] += 1

    # z ≤ z φ(z) for every positive z. Assign overlaps to the first group.
    first = np.zeros_like(norms)
    second = np.zeros_like(norms)
    for z in range(1, limit + 1):
        shift = z * int(phi[z])
        if shift <= limit:
            if prime[z + 1]:
                first[shift:] += norms[: limit + 1 - shift]
            else:
                second[shift:] += restricted[: limit + 1 - shift]
    return first, second


if __name__ == "__main__":
    first, second = counts(500_000)
    assert np.flatnonzero(first + second < 2).tolist() == [0, 1, 6, 7, 22, 3447]
    print("Tail inputs with fewer than two witnesses from z+1 alone",
          np.count_nonzero(first[10001:] < 2))
