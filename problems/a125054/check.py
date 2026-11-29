"""Check the tangent transform and contracted continued fractions against OEIS."""
from argparse import ArgumentParser
from itertools import accumulate
from math import comb
from pathlib import Path


def tangent_transform(count):
    tangent = [1]
    for n in range(count - 1):
        tangent.append(sum(comb(2 * n + 2, 2 * j + 1) * tangent[j] * tangent[n - j]
                           for j in range(n + 1)))
    return [sum(comb(n, j) * tangent[j] for j in range(n + 1)) for n in range(count)]


def entringer_transform(count):
    row = [1]
    tangent = []
    for n in range(1, 2 * count):
        row = [0, *accumulate(reversed(row))]
        if n % 2:
            tangent.append(row[-1])
    return [sum(comb(n, j) * tangent[j] for j in range(n + 1)) for n in range(count)]


def moments(count, diagonal, down):
    state = [1] + [0] * count
    result = []
    for _ in range(count):
        result.append(state[0])
        state = [diagonal(h) * state[h] + down(h + 1) * state[h + 1]
                 + (state[h - 1] if h else 0) for h in range(count)] + [0]
    return result


def check(published):
    count = len(published)
    original = moments(count, lambda n: 8*n*n + 8*n + 3,
                       lambda n: 4*n*n * (4*n*n - 1))
    transformed = moments(count - 1, lambda n: 8*n*n + 16*n + 9,
                          lambda n: (2*n + 1)**2 * ((2*n + 1)**2 - 1))
    assert entringer_transform(count) == tangent_transform(count) == original == published
    assert all(original[n + 1] - original[n] == 2 * value
               for n, value in enumerate(transformed))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bfile", type=Path)
    data = [tuple(map(int, line.split())) for line in parser.parse_args().bfile.read_text().splitlines()
            if line.strip() and not line.startswith("#")]
    assert all(index == n for n, (index, _) in enumerate(data))
    check([value for _, value in data])
    print(f"Matched {len(data)} published terms with Entringer, tangent recurrence, and moment calculations")
