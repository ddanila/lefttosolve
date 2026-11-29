"""Finite locality certificate for the vertical depth-nine strip."""
from itertools import product

from check_vertical_depth_five import rows
from check_vertical_depth_eight import block


def ninth(cells):
    return {q for depth, q in cells if depth == 9}


def expected(k):
    return {k + sign * (k + offset) for sign in (-1, 1) for offset in (5, 7, 9)}


if __name__ == "__main__":
    seed = list(rows({(0, 0)}, 32, max_depth=9))
    for k in range(8, 33, 8):
        assert not ninth(seed[k - 1][1]), k
    assert ninth(seed[6][1]) == {-7, 21}
    assert ninth(seed[14][1]) == expected(15)

    for phase in (0, 8):
        for bits in product((False, True), repeat=5):
            outer = {q for q, bit in zip(range(-96, 33, 32), bits) if bit}
            if phase == 8:
                outer |= {q + 16 for q in outer}
            layers, _ = block(outer, phase, max_depth=9)
            assert not ninth(layers[-1][1]) & set(range(32)), (phase, bits)

    for endpoint in range(0, 321, 64):
        layers, _ = block(set(range(0, endpoint + 1, 64)), 0, max_depth=9)
        assert ninth(layers[6][1]) == expected(endpoint // 2 + 31)
    print("Vertical depth-nine reset and power rows verified")
