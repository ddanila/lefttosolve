"""Cross-check mirror.cpp by inspecting actual squares, without column pruning."""

from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
import tempfile
import unittest


SOURCE = Path(__file__).with_name("mirror.cpp")
HISTOGRAM = {
    48: [870692, 2591876, 3495108, 2833810, 1581190, 638908, 194520, 44426, 7382, 910, 72],
    49: [10142, 19796, 16954, 9536, 3060, 744, 94, 4],
    50: [26, 36, 20, 2],
}


def squares(n):
    return [
        sum(1 << (x * n + y) for x in (a, a + d) for y in (b, b + d))
        for d in range(1, n)
        for a in range(n - d)
        for b in range(n - d)
    ]


def inspect(columns, forbidden):
    """Return full and insertable pair counts, or None for a completed square."""
    n = 2 * len(columns)
    board = sum(mask << (i * n) for i, mask in enumerate(columns + columns[::-1]))
    missing = ((1 << (n * n)) - 1) ^ board
    free = missing
    for square in forbidden:
        gaps = square & missing
        if not gaps:
            return None
        if gaps & (gaps - 1) == 0:
            free &= ~gaps
    if free.bit_count() % 2:
        raise AssertionError("free sites must come in pairs")
    return board.bit_count() // 2, free.bit_count() // 2


def compile_program(directory, n):
    exe = Path(directory) / f"mirror{n}"
    subprocess.run(
        ["g++", "-std=c++20", "-O3", "-march=native", "-Wall", "-Wextra",
         "-pedantic", "-Werror", f"-DSIDE={n}", SOURCE, "-o", exe],
        check=True,
    )
    return exe


def records(lines, n):
    for line in lines:
        p, q, *masks = map(int, line.split())
        if len(masks) != n // 2 or any(x < 0 or x >= 1 << n for x in masks):
            raise ValueError("malformed column mask")
        yield tuple(masks), (p, q)


def histogram(lines):
    counts = {}
    for line in lines:
        p, q, count = map(int, line.split())
        if (p, q) in counts or count <= 0:
            raise ValueError("malformed histogram")
        counts[p, q] = count
    return counts


class MirrorTest(unittest.TestCase):
    def test_small_grids(self):
        with tempfile.TemporaryDirectory() as tmp:
            for n in (2, 4, 6):
                exe = compile_program(tmp, n)
                forbidden = squares(n)
                truth = {}
                for col in product(range(1 << n), repeat=n // 2):
                    pair = inspect(col, forbidden)
                    if pair is not None:
                        truth[col] = pair
                for threshold in range(n * n // 2 + 1):
                    expected = {c: v for c, v in truth.items() if v[0] >= threshold}
                    proc = subprocess.run([exe, str(threshold)], check=True,
                                          capture_output=True, text=True)
                    rows = list(records(proc.stdout.splitlines(), n))
                    self.assertEqual(len(rows), len(expected))
                    self.assertEqual(dict(rows), expected)
                    self.assertEqual(histogram(proc.stderr.splitlines()), Counter(expected.values()))

    def test_threshold_errors(self):
        with tempfile.TemporaryDirectory() as tmp:
            exe = compile_program(tmp, 14)
            for args in ([], ["-1"], ["47"], ["48x"], ["99"], ["48", "49"]):
                self.assertEqual(subprocess.run([exe, *args], capture_output=True).returncode, 2)

    def test_witness(self):
        forbidden = squares(14)
        self.assertEqual(len(forbidden), 819)
        core = (1023, 12873, 6547, 10922, 13342, 7253, 10537)
        self.assertEqual(inspect(core, forbidden)[0], 50)
        self.assertIsNone(inspect((16383,) * 7, forbidden))

    def test_stored_histogram(self):
        self.assertEqual(sum(sum(row) for row in HISTOGRAM.values()), 12319308)
        self.assertEqual([sum(row) for row in HISTOGRAM.values()], [12258894, 60330, 84])
        self.assertEqual([2 * p + len(row) - 1 for p, row in HISTOGRAM.items()], [106, 105, 103])


def check_full(masks, counts):
    """Check a full threshold-48 run using the two output streams."""
    expected = {(p, q): value for p, row in HISTOGRAM.items() for q, value in enumerate(row)}
    with Path(counts).open() as stream:
        if histogram(stream) != expected:
            raise ValueError("changed enumeration")
    seen = {}
    forbidden = squares(14)
    with Path(masks).open() as stream:
        for cols, pair in records(stream, 14):
            if cols in seen or pair[0] < 49 or pair != inspect(cols, forbidden):
                raise ValueError(f"duplicate or invalid core {cols}")
            seen[cols] = pair
    if Counter(seen.values()) != {k: v for k, v in expected.items() if k[0] >= 49}:
        raise ValueError("incorrect set of emitted cores")
    for cols, pair in seen.items():
        reverse = tuple(int(f"{m:014b}"[::-1], 2) for m in cols)
        if seen.get(reverse) != pair:
            raise ValueError("missing reflection")
    print(f"Checked {len(seen)} distinct cores against all {len(forbidden)} squares.")


if __name__ == "__main__":
    import sys

    if sys.argv[1:2] == ["--full"]:
        check_full(*sys.argv[2:])
    else:
        unittest.main()
