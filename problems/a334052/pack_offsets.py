#!/usr/bin/env python3
"""Emit the Lean block table for the offsets printed by screen.cpp."""

import argparse
from pathlib import Path

BLOCK_SIZE = 64
GROUP_SIZE = 32
BASE_WIDTH = 27


def blocks(values):
    base = 0
    for start in range(0, len(values), BLOCK_SIZE):
        terms = values[start : start + BLOCK_SIZE]
        width = max(1, max(terms).bit_length())
        if width >= 16 or min(terms) < 0 or base >= 1 << BASE_WIDTH:
            raise ValueError(f"Block at index {start + 1} exceeds its encoding")
        packed = width | (base << 4)
        for i, term in enumerate(terms):
            packed |= term << (4 + BASE_WIDTH + width * i)
        base += sum(terms)
        yield packed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("terms", type=Path)
    args = parser.parse_args()
    values = []
    for expected_index, line in enumerate(args.terms.read_text().splitlines(), 1):
        index, value = map(int, line.split())
        if index != expected_index:
            raise ValueError(f"Expected index {expected_index}, found {index}")
        values.append(value)

    packed = list(blocks(values))
    print("set_option maxRecDepth 16384 in")
    print("set_option maxHeartbeats 0 in")
    print("private def packedOffsets : Array (Array Nat) := #[")
    for start in range(0, len(packed), GROUP_SIZE):
        print("  #[")
        for block in packed[start : start + GROUP_SIZE]:
            print(f"    {block:#x},")
        print("  ],")
    print("]")


if __name__ == "__main__":
    main()
