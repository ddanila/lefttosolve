"""Finite locality certificate for the diagonal depth-eight strip."""
from itertools import product

from check_diagonal_depth_six import layers


def block(previous_outer):
    retained, births = list(layers({(0, j) for j in previous_outer}, 8, max_depth=8))[-1]
    on = retained | {cell for cell in births if cell[0] == 0}
    return list(layers(on, 8, max_depth=8))


def eighth(row):
    return {j for depth, j in row[1] if depth == 8}


if __name__ == "__main__":
    seed = list(layers({(0, 0)}, 8, max_depth=8))
    assert not eighth(seed[-1])
    assert eighth(seed[6]) == {-8, 7}
    for bits in product((False, True), repeat=9):
        outer = {j for j, bit in zip(range(-16, 49, 8), bits) if bit}
        assert not eighth(block(outer)[-1]) & set(range(8)), bits
    for endpoint in range(0, 129, 16):
        outer = set(range(0, endpoint + 1, 16))
        assert eighth(block(outer)[6]) == {-8, endpoint + 15}
    print("Diagonal depth-eight reset and power rows verified")
