"""Finite locality certificates for depth twelve and vertical depth thirteen."""
from itertools import product

from check_diagonal_depth_six import layers
from check_diagonal_depth_ten import block as diagonal_block
from check_vertical_depth_eight import block as vertical_block
from check_vertical_depth_five import rows


def support(births, depth=12):
    return {index for cell_depth, index in births if cell_depth == depth}


def diagonal_expected(k):
    return {-12, -8, k - 4, k}


def expected_twelve(k):
    positive = {k + 8, k + 10, k + 12}
    if k >= 31:
        positive.update((1, 3))
        positive.update(center + offset for center in range(32, k, 32)
                        for offset in (-3, -1, 1, 3))
    return {k + sign * y for sign in (-1, 1) for y in positive}


def expected_thirteen(k):
    positive = {k + 9, k + 11, k + 13}
    if k >= 31:
        positive.add(4)
        positive.update(center + offset for center in range(32, k, 32)
                        for offset in (-4, 4))
    return {k + sign * y for sign in (-1, 1) for y in positive}


def check_diagonal():
    seed = list(layers({(0, 0)}, 24, max_depth=12))
    for k in (8, 16, 24):
        assert not support(seed[k - 1][1])
    for k in (7, 15):
        assert support(seed[k - 1][1]) == diagonal_expected(k)
    for bits in product((False, True), repeat=7):
        outer = {j for j, bit in zip(range(-32, 17, 8), bits) if bit}
        result = diagonal_block(outer, max_depth=12, reconstruction_blocks=3)
        assert not support(result[-1][1]) & set(range(8)), bits
    for endpoint in range(0, 225, 32):
        result = diagonal_block(set(range(0, endpoint + 1, 32)),
                                max_depth=12, reconstruction_blocks=3)
        assert support(result[6][1]) == diagonal_expected(endpoint + 31)


def check_vertical(depth, first_power_support, expected):
    seed = list(rows({(0, 0)}, 48, max_depth=depth))
    for k in range(8, 49, 8):
        assert not support(seed[k - 1][1], depth)
    assert support(seed[6][1], depth) == first_power_support
    for k in (15, 31):
        assert support(seed[k - 1][1], depth) == expected(k)
    for phase in (0, 8):
        for bits in product((False, True), repeat=5):
            outer = {q for q, bit in zip(range(-96, 33, 32), bits) if bit}
            if phase == 8:
                outer |= {q + 16 for q in outer}
            result, _ = vertical_block(outer, phase, max_depth=depth,
                                       reconstruction_blocks=5)
            assert not support(result[-1][1], depth) & set(range(32)), (phase, bits)
    for endpoint in range(0, 641, 128):
        outer = {q + offset for q in range(0, endpoint + 1, 128) for offset in (0, 32)}
        result, _ = vertical_block(outer, 0, max_depth=depth, reconstruction_blocks=5)
        assert support(result[6][1], depth) == expected(endpoint // 2 + 63)


if __name__ == "__main__":
    check_diagonal()
    check_vertical(12, set(), expected_twelve)
    check_vertical(13, {-7, -3, 17, 21}, expected_thirteen)
    print("Depth-twelve and depth-thirteen reset and power rows verified")
