"""Compare the two A389392 construction families with exact covers."""

from argparse import ArgumentParser
from math import comb

from check import coefficients, exact_shape_sets


def legs(side):
    for first in range(1, side - 1):
        for second in range(1, side - first):
            yield first, second, side - first - second


def three_shapes(first, second, third):
    return (first + second, first), (second + third, second), (third + first, third)


def full_side_family(side):
    return {
        tuple(sorted((*three_shapes(first, second, third), (side, side - inner))))
        for inner in range(3, side)
        for first, second, third in legs(inner)
        if not first == second == third
    }


def split_family(side):
    shapes = set()
    for first, second, third in legs(side):
        base = first + second
        _, other, last = three_shapes(first, second, third)
        for split in range(1, first):
            pieces = ((base, split), (base - split, first - split), other, last)
            if len(set(pieces)) == 4:
                shapes.add(tuple(sorted(pieces)))
    return shapes


def full_side_count(side):
    total = 0
    for inner in range(3, side):
        quotient, remainder = divmod(comb(inner - 1, 2) - (inner % 3 == 0), 3)
        assert remainder == 0
        total += quotient
    return total


def positive_pairs(side, first_weight, second_weight):
    return sum(
        (side - first_weight * first) % second_weight == 0
        for first in range(1, (side - second_weight) // first_weight + 1)
    )


def split_count(side):
    degenerate = (
        2 * positive_pairs(side, 2, 3)
        + 2 * positive_pairs(side, 1, 3)
        + positive_pairs(side, 3, 3)
        - (side % 4 == 0)
    )
    repeated = positive_pairs(side, 4, 2)
    return comb(side - 1, 3) - degenerate - repeated


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, nargs="?", default=50)
    args = parser.parse_args()
    expected = coefficients(max(args.limit, 200))
    for side in range(1, len(expected)):
        assert full_side_count(side) + split_count(side) == expected[side], side
    for side in range(1, args.limit + 1):
        full_side, split = full_side_family(side), split_family(side)
        assert len(full_side) == full_side_count(side), side
        assert len(split) == split_count(side), side
        assert full_side.isdisjoint(split), side
        assert len(full_side) + len(split) == expected[side], side
        if side <= 10:
            assert full_side | split == exact_shape_sets(side), side
    print(f"Checked both families through side {args.limit} and against exact covers through side 10.")


if __name__ == "__main__":
    main()
