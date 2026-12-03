#!/usr/bin/env python3
"""Emit the Lean block table for the offsets printed by screen.cpp."""

import argparse
from bisect import bisect_left
from itertools import accumulate
from pathlib import Path

BLOCK_SIZE = 64
GROUP_SIZE = 32
BASE_WIDTH = 27
SECTION_SIZE = 262144
HALO = 16384
CUT_WIDTH = 18
CUTS_PER_WORD = 16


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


def pair_blocks(packed):
    for start in range(0, len(packed), 2):
        first = packed[start]
        second = packed[start + 1] if start + 1 < len(packed) else 0
        first_width = 4 + BASE_WIDTH + BLOCK_SIZE * (first & 15)
        yield first | (second << first_width)


def section_words(values):
    sums = list(accumulate(values, initial=0))
    if len(sums) >= 1 << CUT_WIDTH:
        raise ValueError(f"Too many prefix sums for the {CUT_WIDTH}-bit encoding")
    word = 0
    count = 0
    for base in range(0, sums[-1] + 1, SECTION_SIZE):
        first = bisect_left(sums, base)
        stop = bisect_left(sums, base + SECTION_SIZE + HALO, lo=first)
        word |= (first | (stop << CUT_WIDTH)) << (2 * CUT_WIDTH * count)
        count += 1
        if count == CUTS_PER_WORD:
            yield word
            word = 0
            count = 0
    if count:
        yield word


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

    packed = list(pair_blocks(list(blocks(values))))
    print("set_option maxRecDepth 16384 in")
    print("set_option maxHeartbeats 0 in")
    print("private def packedOffsets : Nat → Array Nat")
    for group, start in enumerate(range(0, len(packed), GROUP_SIZE)):
        print(f"  | {group} => #[")
        for block in packed[start : start + GROUP_SIZE]:
            print(f"    {block:#x},")
        print("  ]")
    print("  | _ => #[]")
    print("private def packedCuts : Array Nat := #[")
    for word in section_words(values):
        print(f"  {word:#x},")
    print("]")


if __name__ == "__main__":
    main()
