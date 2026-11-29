"""Enumerate four-rectangle tilings via their compressed coordinates."""

from collections import Counter
from itertools import combinations, product


def layouts(width, height):
    board = frozenset(product(range(width), range(height)))

    def visit(uncovered, rectangles):
        if not uncovered:
            if len(rectangles) == 4:
                yield rectangles
            return
        if len(rectangles) == 4:
            return
        x, y = min(uncovered)
        for right in range(x+1, width+1):
            for top in range(y+1, height+1):
                cells = frozenset(product(range(x, right), range(y, top)))
                if cells <= uncovered:
                    yield from visit(uncovered - cells, (*rectangles, (x, y, right, top)))

    for rects in visit(board, ()):
        x_edges = {edge for x, _, right, _ in rects for edge in (x, right)}
        y_edges = {edge for _, y, _, top in rects for edge in (y, top)}
        if len(x_edges) == width+1 and len(y_edges) == height+1:
            yield rects


def templates():
    return {
        (width, height): tuple(layouts(width, height))
        for width, height in product(range(1, 5), repeat=2)
    }


def grid_coordinates(n, segments):
    return [(0, *cuts, n) for cuts in combinations(range(1, n), segments-1)]


def count_from_templates(n, layouts_by_size):
    sets = set()
    for (width, height), patterns in layouts_by_size.items():
        if not patterns:
            continue
        for xs, ys in product(grid_coordinates(n, width), grid_coordinates(n, height)):
            for pattern in patterns:
                shapes = frozenset(
                    tuple(sorted((xs[right]-xs[x], ys[top]-ys[y])))
                    for x, y, right, top in pattern
                )
                if len(shapes) == 4:
                    sets.add(shapes)
    return len(sets)


def main():
    from check import conjectured, count_tilings

    candidates = templates()
    sizes = Counter({size: len(patterns) for size, patterns in candidates.items() if patterns})
    assert sum(sizes.values()) == 25, sizes
    assert max(sum(size) for size in sizes) == 5
    for n in range(1, 36):
        counted = count_from_templates(n, candidates)
        assert counted == conjectured(n), (n, counted)
        if n <= 10:
            assert counted == count_tilings(n), n
    print(f"Verified {sum(sizes.values())} layouts and all counts through side 35.")


if __name__ == "__main__":
    main()
