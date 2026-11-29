"""Finite locality certificate for the diagonal depth-six strip."""
from collections import Counter
from itertools import product

MOVES = [(dx, dy) for dx in (-2, -1, 1, 2) for dy in (-2, -1, 1, 2)
         if abs(dx) + abs(dy) == 3]


def layers(on, steps, max_depth=6):
    for _ in range(steps):
        retained = {(depth + 3, j - 1) for depth, j in on if depth + 3 <= max_depth}
        neighbors = Counter(
            (depth + 3 - dx - dy, j + dx - 1)
            for depth, j in on for dx, dy in MOVES
            if depth + 3 - dx - dy <= max_depth
        )
        births = {cell for cell, count in neighbors.items()
                  if count == 1 and cell not in retained}
        on = retained | births
        yield retained, births


def block(previous_outer):
    retained, births = list(layers({(0, j) for j in previous_outer}, 4))[-1]
    on = retained | {cell for cell in births if cell[0] == 0}
    return list(layers(on, 4))


def sixth(row):
    return {j for depth, j in row[1] if depth == 6}


def expected_support(k):
    return {-6, k} | {j for j in range(k - 5) if j % 4 in (0, 1)}


if __name__ == "__main__":
    assert not sixth(list(layers({(0, 0)}, 4))[-1])
    for bits in product((False, True), repeat=9):
        outer = {j for j, bit in zip(range(-8, 25, 4), bits) if bit}
        assert not sixth(block(outer)[-1]) & set(range(4)), bits
    for endpoint in range(0, 65, 8):
        row = sixth(block(set(range(0, endpoint + 1, 8)))[2])
        assert row == expected_support(endpoint + 7), endpoint
    print("Diagonal depth-six reset and power rows verified")
