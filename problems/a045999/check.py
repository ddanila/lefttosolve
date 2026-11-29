"""Reproduce the published binary run-length data without stripping zeros."""
from itertools import groupby
from urllib.request import urlopen


def next_word(word):
    return "".join(f"{sum(1 for _ in run) % 2}{bit}" for bit, run in groupby(word))


if __name__ == "__main__":
    with urlopen("https://oeis.org/A045999/b045999.txt", timeout=20) as response:
        published = [tuple(map(int, line.split())) for line in response.read().decode().splitlines()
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
