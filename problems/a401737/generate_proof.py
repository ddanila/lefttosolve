#!/usr/bin/env python3
"""Emit the finite-strip proof of A401737 R1.H1."""

from pathlib import Path

COLUMNS = 171
ROWS = 31


def generate():
    grid = [[0] * ROWS for _ in range(COLUMNS)]
    for x, column in enumerate(grid):
        for y in range(ROWS):
            forbidden = {
                grid[x - d][y]
                for d in range(1, min(x, y) + 1)
                if grid[x - d][y] == column[y - d] == grid[x - d][y - d]
            }
            color = 0
            while color in forbidden:
                color += 1
            if color >= 16:
                raise ValueError(f"Color at {(x, y)} exceeds four bits")
            column[y] = color
    return grid


def main():
    directory = Path(__file__).resolve().parent
    print((directory / "certificate-prefix.lean.in").read_text(), end="")
    print("private def packed : Array Nat := #[")
    for column in generate():
        print(f"  {sum(color << (4 * y) for y, color in enumerate(column)):#x},")
    print("]")
    print((directory / "certificate-suffix.lean.in").read_text(), end="")


if __name__ == "__main__":
    main()
