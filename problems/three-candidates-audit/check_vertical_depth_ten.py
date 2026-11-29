"""Finite locality certificate for the vertical depth-ten and depth-eleven strips."""
from itertools import product

from check_vertical_depth_five import rows
from check_vertical_depth_eight import block


def support(cells, depth):
    return {q for cell_depth, q in cells if cell_depth == depth}


def expected(k, depth):
    ordinates = range(k + depth - 6, k + depth + 1, 2)
    return {k + sign * y for sign in (-1, 1) for y in ordinates}


def check_depth(depth, first_power_support):
    seed = list(rows({(0, 0)}, 40, max_depth=depth))
    for k in range(8, 41, 8):
        assert not support(seed[k - 1][1], depth), k
    assert support(seed[6][1], depth) == first_power_support
    for k in (15, 31):
        assert support(seed[k - 1][1], depth) == expected(k, depth), k

    for phase in (0, 8):
        for bits in product((False, True), repeat=7):
            outer = {q for q, bit in zip(range(-128, 65, 32), bits) if bit}
            if phase == 8:
                outer |= {q + 16 for q in outer}
            layers, _ = block(outer, phase, max_depth=depth, reconstruction_blocks=4)
            assert not support(layers[-1][1], depth) & set(range(32)), (phase, bits)

    for endpoint in range(0, 769, 128):
        outer = {q + offset for q in range(0, endpoint + 1, 128)
                 for offset in (0, 16, 32, 48)}
        layers, _ = block(outer, 8, max_depth=depth, reconstruction_blocks=4)
        assert support(layers[6][1], depth) == expected(endpoint // 2 + 63, depth)


if __name__ == "__main__":
    check_depth(10, set())
    check_depth(11, {-7, 21})
    print("Vertical depth-ten and depth-eleven reset and power rows verified")
