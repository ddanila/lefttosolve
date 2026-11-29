"""Finite locality certificate for the vertical depth-eight strip."""
from itertools import product

from check_vertical_depth_five import rows


def eighth(cells):
    return {q for depth, q in cells if depth == 8}


def midpoint_births(outer):
    return {q - 8 for q in outer} ^ {q + 24 for q in outer}


def block(outer, phase, max_depth=8, reconstruction_blocks=3):
    on = {(0, q) for q in outer}
    for _ in range(reconstruction_blocks):
        previous_outer = {q for depth, q in on if depth == 0}
        retained, births = list(rows(on, 8, max_depth=max_depth))[-1]
        phase = 8 - phase
        on = retained | {cell for cell in births if cell[0] == 0}
        if phase == 8:
            on.update((8, q) for q in midpoint_births(previous_outer))
    return list(rows(on, 8, max_depth=max_depth)), {q for depth, q in on if depth == 0}


def expected_power_row(k):
    return {k + sign * (k + offset) for sign in (-1, 1) for offset in (4, 6, 8)}


if __name__ == "__main__":
    seed = list(rows({(0, 0)}, 32, max_depth=8))
    previous_outer = {0}
    for k in range(8, 33, 8):
        births = seed[k - 1][1]
        expected = midpoint_births(previous_outer) if k % 16 == 8 else set()
        assert eighth(births) == expected, k
        previous_outer = {q for depth, q in births if depth == 0}
    assert eighth(seed[6][1]) == {18, -4}
    assert eighth(seed[14][1]) == expected_power_row(15)

    for phase in (0, 8):
        for bits in product((False, True), repeat=5):
            outer = {q for q, bit in zip(range(-96, 33, 32), bits) if bit}
            if phase == 8:
                outer |= {q + 16 for q in outer}
            layers, previous_outer = block(outer, phase)
            actual = eighth(layers[-1][1])
            expected = midpoint_births(previous_outer) if phase == 8 else set()
            assert actual & set(range(32)) == expected & set(range(32)), (phase, bits)

    for endpoint in range(0, 321, 64):
        layers, _ = block(set(range(0, endpoint + 1, 64)), 0)
        assert eighth(layers[6][1]) == expected_power_row(endpoint // 2 + 31)
    print("Vertical depth-eight reset and power rows verified")
