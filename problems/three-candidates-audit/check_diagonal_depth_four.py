"""Finite locality certificate for the diagonal depth-four recurrence."""
from itertools import product

def exactly_one(*rows):
    return {j for j in set.union(*rows) if sum(j in row for row in rows) == 1}

def shift(row, delta):
    return {j + delta for j in row}

def layers(outer):
    depth_two = set()
    depth_four = set()
    for _ in range(4):
        depth_four = exactly_one(depth_four, shift(depth_four, 1),
                                 shift(depth_two, 1), shift(depth_two, -2),
                                 outer, shift(outer, -3))
        depth_two = exactly_one(depth_two, shift(depth_two, 1),
                                shift(outer, 1), shift(outer, -2))
        outer ^= shift(outer, 1)
        yield depth_four

for bits in product((False, True), repeat=5):
    outer = {j for j, bit in zip(range(-4, 16, 4), bits) if bit}
    assert not set(range(4)) & list(layers(outer))[-1], bits

for r in range(0, 33, 4):
    k = r + 3
    assert list(layers(set(range(0, r + 1, 4))))[2] == {-4, k} | set(range(-1, k - 2))
print("All reset and interval cases verified")
