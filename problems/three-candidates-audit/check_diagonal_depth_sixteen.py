"""Finite locality certificate for the diagonal depth-sixteen strip."""
from itertools import product

from check_diagonal_depth_six import layers


def reconstructed(outer, max_depth):
    on = {(0, j) for j in outer}
    for _ in range(4):
        retained, births = list(layers(on, 8, max_depth=max_depth))[-1]
        on = retained | {cell for cell in births if cell[0] == 0}
    return on


def block(outer):
    return list(layers(reconstructed(outer, 16), 16, max_depth=16))


def support(row):
    return {j for depth, j in row[1] if depth == 16}


if __name__ == "__main__":
    seed = list(layers({(0, 0)}, 48, max_depth=16))
    for k in (16, 32, 48):
        assert not support(seed[k - 1]), k
    for k in (15, 31):
        assert support(seed[k - 1]) == {-16, k}
    assert support(seed[6]) == {-15, -14, -13, 4, 5, 6}

    for bits in product((False, True), repeat=5):
        outer = {j for j, bit in zip(range(-48, 17, 16), bits) if bit}
        assert not support(block(outer)[-1]) & set(range(16)), bits

    for endpoint in range(0, 385, 64):
        outer = {j + offset for j in range(0, endpoint + 1, 64)
                 for offset in (0, 16)}
        assert support(block(outer)[14]) == {-16, endpoint + 63}
    print("Diagonal depth-sixteen reset and power rows verified")
