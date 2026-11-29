"""Finite locality certificates for the two depth-twenty strips."""
from itertools import product

from check_diagonal_depth_eighteen import block as diagonal_block
from check_diagonal_depth_six import layers
from check_vertical_depth_five import rows
from check_vertical_depth_six import restart
from check_vertical_depth_sixteen import reconstructed, reflected, support

DEPTH = 20


def check_diagonal():
    seed = list(layers({(0, 0)}, 48, max_depth=DEPTH))
    for k in (16, 32, 48):
        assert not support(seed[k - 1], DEPTH)
    assert support(seed[6], DEPTH) == {-17, -16, -15, -14, 1, 2, 3, 4}
    for k in (15, 31):
        assert support(seed[k - 1], DEPTH) == {-20, -16, k - 4, k}
    for bits in product((False, True), repeat=7):
        outer = {j for j, bit in zip(range(-64, 33, 16), bits) if bit}
        result = diagonal_block(outer, max_depth=DEPTH)
        assert not support(result[-1], DEPTH) & set(range(16)), bits
    for endpoint in range(0, 385, 64):
        result = diagonal_block(set(range(0, endpoint + 1, 64)), max_depth=DEPTH)
        k = endpoint + 63
        assert support(result[14], DEPTH) == {-20, -16, k - 4, k}


def vertical_test(outer):
    on = reconstructed(outer, DEPTH)
    for _ in range(2):
        on = restart(list(rows(on, 32, max_depth=DEPTH))[-1])
    return list(rows(on, 32, max_depth=DEPTH))


def vertical_expected(k):
    positive = {1, 3, k + 16, k + 18, k + 20}
    positive.update(center + offset for center in range(32, k, 32)
                    for offset in (-3, -1, 1, 3))
    return reflected(k, positive)


def check_vertical():
    seed = list(rows({(0, 0)}, 176, max_depth=DEPTH))
    for k in range(32, 177, 32):
        assert not support(seed[k - 1], DEPTH), k
    assert support(seed[6], DEPTH) == reflected(7, (11,))
    assert not support(seed[14], DEPTH)
    for k in (31, 63, 127):
        assert support(seed[k - 1], DEPTH) == vertical_expected(k)

    for bits in product((False, True), repeat=8):
        outer = {q + offset for q, bit in zip(range(-384, 65, 64), bits) if bit
                 for offset in (0, 32)}
        assert not support(vertical_test(outer)[-1], DEPTH) & set(range(64)), bits

    for endpoint in range(0, 2561, 512):
        outer = {q + offset for q in range(0, endpoint + 1, 512)
                 for offset in (0, 32, 128, 160)}
        assert support(vertical_test(outer)[30], DEPTH) == vertical_expected(endpoint // 2 + 255)


if __name__ == "__main__":
    check_diagonal()
    print("Diagonal depth-twenty reset and power rows verified", flush=True)
    check_vertical()
    print("Vertical depth-twenty reset and power rows verified")
