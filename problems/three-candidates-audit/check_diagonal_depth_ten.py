"""Finite locality certificate for the diagonal depth-ten strip."""
from itertools import product

from check_diagonal_depth_six import layers


def block(outer, max_depth=10, reconstruction_blocks=2):
    on = {(0, j) for j in outer}
    for _ in range(reconstruction_blocks):
        retained, births = list(layers(on, 8, max_depth=max_depth))[-1]
        on = retained | {cell for cell in births if cell[0] == 0}
    return list(layers(on, 8, max_depth=max_depth))


def tenth(row):
    return {j for depth, j in row[1] if depth == 10}


def expected(k):
    return {-10, -6, k - 4, k}


if __name__ == "__main__":
    seed = list(layers({(0, 0)}, 16, max_depth=10))
    for k in (8, 16):
        assert not tenth(seed[k - 1])
    for k in (7, 15):
        assert tenth(seed[k - 1]) == expected(k)

    for bits in product((False, True), repeat=6):
        outer = {j for j, bit in zip(range(-24, 17, 8), bits) if bit}
        assert not tenth(block(outer)[-1]) & set(range(8)), bits

    for endpoint in range(0, 225, 32):
        outer = {j + offset for j in range(0, endpoint + 1, 32)
                 for offset in (0, 8)}
        assert tenth(block(outer)[6]) == expected(endpoint + 31)
    print("Diagonal depth-ten reset and power rows verified")
