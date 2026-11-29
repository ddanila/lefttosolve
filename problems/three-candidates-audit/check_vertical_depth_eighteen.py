"""Finite locality certificate for vertical depths eighteen and nineteen."""
from itertools import product

from check_vertical_depth_five import rows
from check_vertical_depth_six import restart
from check_vertical_depth_sixteen import reconstructed, reflected, support


def test_block(outer, depth):
    on = reconstructed(outer, depth)
    on = restart(list(rows(on, 32, max_depth=depth))[-1])
    return list(rows(on, 32, max_depth=depth))


def expected(k, depth):
    positive = set(range(k + depth - 6, k + depth + 1, 2))
    if depth == 19:
        positive.add(4)
        positive.update(center + offset for center in range(32, k, 32)
                        for offset in (-4, 4))
    return reflected(k, positive)


def check_depth(depth, small_rows):
    seed = list(rows({(0, 0)}, 144, max_depth=depth))
    for k in (32, 64, 96, 128):
        assert not support(seed[k - 1], depth), k
    for k, ordinates in zip((7, 15), small_rows):
        assert support(seed[k - 1], depth) == reflected(k, ordinates)
    for k in (31, 63, 127):
        assert support(seed[k - 1], depth) == expected(k, depth), k

    for bits in product((False, True), repeat=7):
        outer = {q + offset for q, bit in zip(range(-320, 65, 64), bits) if bit
                 for offset in (0, 32)}
        assert not support(test_block(outer, depth)[-1], depth) & set(range(64)), bits

    for endpoint in range(0, 2561, 512):
        outer = {q + offset for q in range(0, endpoint + 1, 512)
                 for offset in range(0, 225, 32)}
        assert support(test_block(outer, depth)[30], depth) == expected(endpoint // 2 + 255, depth)


if __name__ == "__main__":
    check_depth(18, ((), ()))
    check_depth(19, ((14,), (30,)))
    print("Vertical depth-eighteen and depth-nineteen reset and power rows verified")
