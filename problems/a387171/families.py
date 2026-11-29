"""Check the disjoint parameter families for four distinct rectangle shapes."""

from itertools import combinations, product

from check import conjectured
from layouts import grid_coordinates, templates


def shape_set(*rectangles):
    return frozenset(tuple(sorted(rectangle)) for rectangle in rectangles)


def canonical_families(n):
    t = (n-1)//2

    strips = (
        shape_set(*((n, side) for side in widths))
        for widths in combinations(range(1, n), 4) if sum(widths) == n
    )
    one_full_parallel = (
        shape_set((n, n-height), *((height, side) for side in widths))
        for height in range(1, n)
        for widths in combinations(range(1, n), 3) if sum(widths) == n
    )
    one_full_split = (
        shape_set((n, n-height), (a, p), (a, height-p), (n-a, height))
        for height in range(1, n)
        for a in range(1, n) if a != height
        for p in range(1, (height+1)//2)
    )
    two_full = (
        shape_set((b, n), (c, n), (n-b-c, p), (n-b-c, n-p))
        for b, c in combinations(range(1, n), 2) if b+c < n
        for p in range(1, t+1)
    )
    split_columns = (
        shape_set((a, p), (a, n-p), (n-a, q), (n-a, n-q))
        for a, p, q in product(range(1, n//2+1), range(1, t+1), range(1, t+1))
        if (p < q if 2*a == n else (p != q or a < p))
    )
    return strips, one_full_parallel, one_full_split, two_full, split_columns


def shape_sets_from_layouts(n, layouts_by_size):
    sets = set()
    for (width, height), patterns in layouts_by_size.items():
        if not patterns:
            continue
        for xs, ys in product(grid_coordinates(n, width), grid_coordinates(n, height)):
            for pattern in patterns:
                shapes = shape_set(*((xs[right]-xs[x], ys[top]-ys[y]) for x, y, right, top in pattern))
                if len(shapes) == 4:
                    sets.add(shapes)
    return sets


def count_families(n):
    t = (n-1)//2
    distinct_parts = [
        sum(sum(parts) == n for parts in combinations(range(1, n), k)) for k in (3, 4)
    ]
    return [
        distinct_parts[1],
        (n-1)*distinct_parts[0],
        (n-2)*sum((h-1)//2 for h in range(1, n)),
        t*t*((n-2)//2),
        t**3-t-(t*(t-1)//2 if n % 2 else 0),
    ]


def main():
    layouts_by_size = templates()
    for n in range(1, 36):
        union = set()
        counts = []
        for family in canonical_families(n):
            count = 0
            for shapes in family:
                assert len(shapes) == 4 and shapes not in union, (n, shapes)
                union.add(shapes)
                count += 1
            counts.append(count)
        assert union == shape_sets_from_layouts(n, layouts_by_size), n
        assert counts == count_families(n), (n, counts)
        assert len(union) == conjectured(n), n
    print("Verified five disjoint families against all compressed layouts through side 35.")


if __name__ == "__main__":
    main()
