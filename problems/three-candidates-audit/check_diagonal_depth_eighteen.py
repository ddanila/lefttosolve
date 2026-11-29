"""Finite locality certificate for the diagonal depth-eighteen strip."""
from itertools import product

from check_diagonal_depth_six import layers
from check_diagonal_depth_sixteen import reconstructed


def block(outer, max_depth=18):
    on = reconstructed(outer, max_depth)
    retained, births = list(layers(on, 16, max_depth=max_depth))[-1]
    on = retained | {cell for cell in births if cell[0] == 0}
    return list(layers(on, 16, max_depth=max_depth))


def support(row):
    return {j for depth, j in row[1] if depth == 18}


def expected(k):
    return {-18, -14, k - 4, k}


if __name__ == "__main__":
    seed = list(layers({(0, 0)}, 48, max_depth=18))
    for k in (16, 32, 48):
        assert not support(seed[k - 1]), k
    for k in (15, 31):
        assert support(seed[k - 1]) == expected(k)
    assert support(seed[6]) == {-16, -15, -14, 3, 4, 5}

    for bits in product((False, True), repeat=7):
        outer = {j for j, bit in zip(range(-64, 33, 16), bits) if bit}
        assert not support(block(outer)[-1]) & set(range(16)), bits

    for endpoint in range(0, 385, 64):
        assert support(block(set(range(0, endpoint + 1, 64)))[14]) == expected(endpoint + 63)
    print("Diagonal depth-eighteen reset and power rows verified")
