"""Finite locality certificates for depth fourteen and vertical depth fifteen."""
from itertools import product

from check_diagonal_depth_six import layers
from check_diagonal_depth_ten import block as diagonal_block
from check_vertical_depth_eight import block as vertical_block
from check_vertical_depth_five import rows


def support(row, depth=14):
    return {index for cell_depth, index in row[1] if cell_depth == depth}


def vertical_test_block(outer, depth):
    first_half, _ = vertical_block(outer, 0, max_depth=depth, reconstruction_blocks=6)
    retained, births = first_half[-1]
    second_half = list(rows(retained | births, 8, max_depth=depth))
    return first_half + second_half


def vertical_expected(k, depth):
    offsets = range(depth - 6, depth + 1, 2)
    return {k + sign * (k + offset) for sign in (-1, 1) for offset in offsets}


def check_diagonal():
    seed = list(layers({(0, 0)}, 24, max_depth=14))
    for k in (8, 16, 24):
        assert not support(seed[k - 1])
    for k in (7, 15):
        assert support(seed[k - 1]) == {-14, k}
    for bits in product((False, True), repeat=7):
        outer = {j for j, bit in zip(range(-32, 17, 8), bits) if bit}
        result = diagonal_block(outer, max_depth=14, reconstruction_blocks=3)
        assert not support(result[-1]) & set(range(8)), bits
    for endpoint in range(0, 225, 32):
        result = diagonal_block(set(range(0, endpoint + 1, 32)),
                                max_depth=14, reconstruction_blocks=3)
        assert support(result[6]) == {-14, endpoint + 31}


def check_vertical(depth, first_power_support):
    seed = list(rows({(0, 0)}, 64, max_depth=depth))
    for k in range(16, 65, 16):
        assert not support(seed[k - 1], depth)
    assert support(seed[6], depth) == first_power_support
    for k in (15, 31):
        assert support(seed[k - 1], depth) == vertical_expected(k, depth)
    for bits in product((False, True), repeat=6):
        outer = {q for q, bit in zip(range(-128, 33, 32), bits) if bit}
        assert not support(vertical_test_block(outer, depth)[-1], depth) & set(range(32)), bits
    for endpoint in range(0, 641, 128):
        result = vertical_test_block(set(range(0, endpoint + 1, 128)), depth)
        assert support(result[14], depth) == vertical_expected(endpoint // 2 + 63, depth)


if __name__ == "__main__":
    check_diagonal()
    check_vertical(14, set())
    check_vertical(15, {-7, -3, 17, 21})
    print("Depth-fourteen and depth-fifteen reset and power rows verified")
