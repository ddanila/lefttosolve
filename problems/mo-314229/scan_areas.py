"""Scan the square-area equation shared by the seven R2.H2 inventories."""

import argparse
from math import isqrt


def candidates(limit):
    """Yield the index and side of every candidate through the inclusive limit."""
    for index in range(48, limit + 1):
        area = index * (index + 1) * (index + 2) // 3 - 19_600
        side = isqrt(area)
        if side * side == area:
            yield index, side


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10_000_000)
    args = parser.parse_args()
    for index, side in candidates(args.limit):
        print(f"N={index}, side={side}")
