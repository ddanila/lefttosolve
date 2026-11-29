"""Exact transfers between sampled powers using only initial strip data."""
from collections import Counter

from check_knight_boundary_successors import strip_rows
from check_vertical_depth_five import MOVES


def reflect_sector(points):
    return {(a * u, b * v) for x, y in points if x >= y >= 0
            for u, v in ((x, y), (y, x)) for a in (-1, 1) for b in (-1, 1)}


def initial_shell(k):
    (diagonal_old, diagonal_births), (vertical_old, vertical_births) = strip_rows(k)

    def points(diagonal, vertical):
        result = {(2 * k - d, q - k) for d, q in vertical}
        result.update((k + j, 2 * k - d - j) for d, j in diagonal)
        return reflect_sector(result)

    births = points(diagonal_births, vertical_births)
    occupied = points(diagonal_old | diagonal_births, vertical_old | vertical_births)
    return occupied, births


def depth(k, position):
    x, y = map(abs, position)
    return min(2 * k - max(x, y), 3 * k - x - y)


def annulus_transfer(generation):
    k = generation - 1
    occupied, frontier = initial_shell(k)
    occupied = {p for p in occupied if depth(k, p) <= 15}
    neighbors = Counter((x + dx, y + dy) for x, y in occupied for dx, dy in MOVES)
    for _ in range(generation):
        affected = {(x + dx, y + dy) for x, y in frontier for dx, dy in MOVES}
        frontier = {p for p in affected
                    if depth(k, p) <= 12 and p not in occupied and neighbors[p] == 1}
        occupied.update(frontier)
        neighbors.update((x + dx, y + dy) for x, y in frontier for dx, dy in MOVES)
    return frontier


if __name__ == "__main__":
    for generation in (32, 64, 128, 256):
        frontier = annulus_transfer(generation)
        _, expected = initial_shell(2 * generation - 1)
        assert frontier == expected, generation
        print(f"Exact annular transfer verified from {generation} to {2 * generation}")
