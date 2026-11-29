"""Finite locality certificate for vertical depths sixteen and seventeen."""
from itertools import product

from check_vertical_depth_eight import block
from check_vertical_depth_five import rows
from check_vertical_depth_six import restart


def reconstructed(outer, depth):
    first_blocks, _ = block(outer, 0, max_depth=depth, reconstruction_blocks=5)
    on = restart(first_blocks[-1])
    for _ in range(2):
        on = restart(list(rows(on, 16, max_depth=depth))[-1])
    return on


def test_block(outer, depth):
    return list(rows(reconstructed(outer, depth), 32, max_depth=depth))


def support(row, depth):
    return {q for cell_depth, q in row[1] if cell_depth == depth}


def reflected(k, ordinates):
    return {k + sign * y for sign in (-1, 1) for y in ordinates}


def expected(k, depth):
    return reflected(k, range(k + depth - 4, k + depth + 1, 2))


def check_depth(depth, first_ordinates, second_ordinates):
    seed = list(rows({(0, 0)}, 112, max_depth=depth))
    for k in (32, 64, 96):
        assert not support(seed[k - 1], depth), k
    assert support(seed[6], depth) == reflected(7, first_ordinates)
    assert support(seed[14], depth) == reflected(15, second_ordinates)
    for k in (31, 63):
        assert support(seed[k - 1], depth) == expected(k, depth), k

    for bits in product((False, True), repeat=6):
        outer = {q + offset for q, bit in zip(range(-256, 65, 64), bits) if bit
                 for offset in (0, 32)}
        assert not support(test_block(outer, depth)[-1], depth) & set(range(64)), bits

    for endpoint in range(0, 1281, 256):
        outer = {q + offset for q in range(0, endpoint + 1, 256) for offset in (0, 32)}
        result = test_block(outer, depth)
        assert support(result[30], depth) == expected(endpoint // 2 + 127, depth)


if __name__ == "__main__":
    check_depth(16, (), (27,))
    check_depth(17, (14,), (30,))
    print("Vertical depth-sixteen and depth-seventeen reset and power rows verified")
