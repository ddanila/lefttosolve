"""Finite locality certificate for the vertical depth-seven strip."""
from itertools import product

from check_vertical_depth_five import rows
from check_vertical_depth_six import block


def seventh(row):
    return {q for depth, q in row[1] if depth == 7}


def expected(k):
    ordinates = range(k + 1, k + 8, 2)
    return {k + sign * y for sign in (-1, 1) for y in ordinates}


if __name__ == "__main__":
    seed = list(rows({(0, 0)}, 16, max_depth=7))
    for k in (7, 15):
        assert seventh(seed[k - 1]) == expected(k)
    for k in (8, 16):
        assert not seventh(seed[k - 1])
    for bits in product((False, True), repeat=7):
        outer = {q for q, bit in zip(range(-64, 33, 16), bits) if bit}
        assert not seventh(block(outer, max_depth=7)[-1]) & set(range(16)), bits
    for endpoint in range(0, 257, 64):
        outer = {q + offset for q in range(0, endpoint + 1, 64)
                 for offset in (0, 16)}
        assert seventh(block(outer, max_depth=7)[6]) == expected(endpoint // 2 + 31)
    print("Vertical depth-seven reset and power rows verified")
