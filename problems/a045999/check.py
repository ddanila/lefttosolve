"""Reproduce the published binary run-length data without stripping zeros."""
from argparse import ArgumentParser
from itertools import groupby
from pathlib import Path


def next_word(word):
    return "".join(f"{sum(1 for _ in run) % 2}{bit}" for bit, run in groupby(word))


def predicted_increment(n):
    if n < 8:
        return (1, 0, 2, 2, 0, 0, 2, 2)[n]
    block, phase = divmod(n, 4)
    pauses = block == 2 or format(block + 1, "b").startswith("111")
    return 2 if phase < 2 and not pauses else 0


def binary_growth(limit):
    """Yield increments using the right-indexed XOR rule, with a fixed ghost bit."""
    yield 1
    width = 1
    state = 1  # Low bit is the ghost; the first live site starts at zero.
    for _ in range(1, limit):
        left = (state >> width) & 1
        grows = left != (width % 2 == 0)
        state = (state ^ (state << 1)) & ((1 << (width + 1)) - 1)
        width += grows
        yield 2 * grows


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bfile", type=Path, help="Downloaded OEIS b045999.txt")
    path = parser.parse_args().bfile
    published = [tuple(map(int, line.split())) for line in path.read_text().splitlines()
                 if line.strip() and not line.startswith("#")]
    word = "1"
    lengths = [len(word)]
    for n, fast_increment in enumerate(binary_growth(8192)):
        after = next_word(word)
        increment = len(after) - len(word)
        if n > 0:
            assert increment == 2 * (word[0] != word[1])
        assert increment == fast_increment == predicted_increment(n), n
        lengths.append(len(after))
        word = after
    assert all(lengths[n] == length for n, length in published)
    for exponent in range(4, 14):
        n = 2 ** exponent
        assert lengths[n] == 3 * n // 4 + 2
    for n, increment in enumerate(binary_growth(131072)):
        assert increment == predicted_increment(n), n
    print(f"Matched {len(published)} OEIS lengths, 8192 literal increments, "
          "and 131072 XOR increments")
