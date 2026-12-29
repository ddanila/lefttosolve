"""Verify the finite A350400 R1.H3 search from two independent count tables."""
import argparse
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

from generate import witnesses


def read_counts(path, start, stop, step):
    data = path.read_bytes()
    print(path.name, sha256(data).hexdigest())
    rows = (map(int, row.split()) for row in data.splitlines())
    for expect, row in zip(range(start, stop + 1, step), rows, strict=True):
        k, count = row
        if k != expect or not 0 <= count <= k:
            raise ValueError(f'Unexpected row {k} {count} in {path.name}')
        yield k, count


def check(directory, table):
    for part in ('prefix', 'extra'):
        if (directory / f'product.{part}').read_bytes() != (directory / f'square.{part}').read_bytes():
            raise ValueError(f'The two implementations disagree on the {part} counts')

    first, multiplicities = {}, {}
    total = 0
    for k, count in read_counts(directory / 'product.prefix', 1, 1_800_000, 1):
        first.setdefault(count, k)
        if count > 1000:
            total += 1
            multiplicities[count] = multiplicities.get(count, 0) + 1
    for n, k in enumerate(witnesses(table)):
        if first.get(n) != k:
            raise ValueError(f'Mismatch with the OEIS entry for {n}')
    print('All 1,001 OEIS minima match')
    print('First count over 1,000 at', min((first[n], n) for n in multiplicities))
    print('Qualifying indices', total, 'distinct counts', len(multiplicities))
    print('First missing count in the prefix', next(n for n in range(len(first) + 1) if n not in first))

    # Additional indices provide witnesses only. No absence or minimality inference
    # is made from the sparse part of the search.
    seen = first.copy()
    for j, count in read_counts(directory / 'product.extra', 1_800_015, 5_400_000, 15):
        seen.setdefault(count, j)
    ratios = []
    extra = 0
    for n, occurrences in multiplicities.items():
        k = first[n]
        j = seen.get(n - 1)
        if j is None or j > 3 * k:
            raise ValueError(f'Missing witness for count {n} at {k}')
        ratios.append((Fraction(j, k), k, j, n))
        if j > 1_800_000:
            extra += occurrences
    print('Indices using additional witnesses', extra)
    print('Largest chosen j/k and its k, j, n', max(ratios))
    print('All counts attained through', next(n for n in range(len(seen) + 1) if n not in seen) - 1)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('oeis_table', type=Path)
    args = parser.parse_args()
    check(args.directory, args.oeis_table)
