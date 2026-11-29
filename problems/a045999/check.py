"""Reproduce the published binary run-length data without stripping zeros."""
from argparse import ArgumentParser
from itertools import groupby
from pathlib import Path


def next_word(word):
    return "".join(f"{sum(1 for _ in run) % 2}{bit}" for bit, run in groupby(word))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bfile", type=Path, help="Downloaded OEIS b045999.txt")
    path = parser.parse_args().bfile
    published = [tuple(map(int, line.split())) for line in path.read_text().splitlines()
                 if line.strip() and not line.startswith("#")]
    word = "1"
    lengths = []
    for _ in range(4097):
        lengths.append(len(word))
        word = next_word(word)
    assert all(lengths[n] == length for n, length in published)
    for exponent in range(4, 13):
        n = 2 ** exponent
        assert lengths[n] == 3 * n // 4 + 2
    print(f"Matched {len(published)} OEIS terms and checked powers of two through 4096")
