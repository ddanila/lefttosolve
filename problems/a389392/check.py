"""Check the A389392 generating function and enumerate small tilings."""

from argparse import ArgumentParser
from collections import defaultdict


def rotations(vertices):
    for _ in range(6):
        yield vertices
        vertices = tuple((-y, x + y) for x, y in vertices)


def exact_shape_sets(side):
    cells = [
        (3 * x + offset, 3 * y + offset)
        for x in range(side)
        for y in range(side - x)
        for offset in (1, 2)
        if 3 * (x + y) + 2 * offset < 3 * side
    ]
    assert len(cells) == side * side
    placements = defaultdict(list)
    for base in range(2, side + 1):
        for leg in range(1, base):
            shape = (base, leg)
            for vertices in rotations(((0, 0), (base, 0), (base - leg, leg), (0, leg))):
                min_x = min(x for x, y in vertices)
                min_y = min(y for x, y in vertices)
                max_sum = max(x + y for x, y in vertices)
                for dx in range(-min_x, side - max_sum + min_y + 1):
                    for dy in range(-min_y, side - max_sum - dx + 1):
                        corners = [(3 * (x + dx), 3 * (y + dy)) for x, y in vertices]
                        edges = list(zip(corners, corners[1:] + corners[:1]))
                        inside = [
                            i for i, (x, y) in enumerate(cells)
                            if all(
                                (bx - ax) * (y - ay) >= (by - ay) * (x - ax)
                                for (ax, ay), (bx, by) in edges
                            )
                        ]
                        assert len(inside) == leg * (2 * base - leg)
                        mask = sum(1 << i for i in inside)
                        for i in inside:
                            placements[i].append((mask, shape))

    solutions = set()

    def cover(uncovered, shapes):
        if not uncovered:
            if len(shapes) == 4:
                solutions.add(tuple(sorted(shapes)))
            return
        if len(shapes) == 4:
            return
        first = (uncovered & -uncovered).bit_length() - 1
        for mask, shape in placements[first]:
            if uncovered & mask == mask and shape not in shapes:
                cover(uncovered ^ mask, (*shapes, shape))

    cover((1 << len(cells)) - 1, ())
    return solutions


def coefficients(limit):
    numerator = (1, 9, 19, 29, 27, 14, 3, -6)
    result = [0] * (limit + 1)
    for index, value in enumerate(numerator, start=5):
        if index <= limit:
            result[index] = value
    # Divide by (1 + x²)(1 − x²)²(1 − x³)² in the series ring.
    for step, sign in ((2, -1), (2, 1), (2, 1), (3, 1), (3, 1)):
        for index in range(step, limit + 1):
            result[index] += sign * result[index - step]
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bfile", help="OEIS A389392 b-file")
    args = parser.parse_args()
    with open(args.bfile, encoding="utf-8") as rows:
        expected = dict(
            tuple(map(int, row.split()))
            for row in rows
            if row.strip() and not row.startswith("#")
        )
    series = coefficients(max(expected))
    assert all(series[index] == value for index, value in expected.items())
    for side in range(1, 11):
        assert len(exact_shape_sets(side)) == expected[side]
    print(f"Matched {len(expected)} coefficients and independently enumerated sides 1–10.")


if __name__ == "__main__":
    main()
