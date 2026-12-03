#!/usr/bin/env python3
"""Emit the Lean constant for the offsets printed by screen.cpp."""

import argparse
from pathlib import Path
import textwrap

DIGITS = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
OFFSET_WIDTH = 14
CHUNK_WIDTH = 4032


def pack(values):
    buffer = 0
    width = 0
    for value in values:
        if not 0 <= value < 1 << OFFSET_WIDTH:
            raise ValueError(f"Offset outside {OFFSET_WIDTH}-bit encoding: {value}")
        buffer |= value << width
        width += OFFSET_WIDTH
        while width >= 6:
            yield DIGITS[buffer & 63]
            buffer >>= 6
            width -= 6
    if width:
        yield DIGITS[buffer]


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
    encoded = "".join(pack(values))
    print("private def packedOffsets : Array String := #[")
    print(",\n".join(f'  "{chunk}"' for chunk in textwrap.wrap(encoded, CHUNK_WIDTH)))
    print("]")


if __name__ == "__main__":
    main()
