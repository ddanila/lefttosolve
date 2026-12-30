#!/usr/bin/env python3
"""Read the A381616 Lean data and independently check the sparse prime schedule."""

import argparse
from bisect import bisect_left
from collections import defaultdict
from hashlib import sha1, sha256
from math import gcd, isqrt
from pathlib import Path
import re


TARGET = 'oeis-a381616.R1.H2.R1.H2.R1.H1'
DEFAULT = Path(__file__).resolve().parents[2] / 'proofs' / (TARGET + '.lean')
BFILE = '2bc06653edab2a9805c42f0a70c68d8afcc0ea9d4823e76b85e6d1cd88121c75'
OLD = 'e940e59d5a3d712f3f8756b08353dda3ab162d4a'


def require(valid, label):
    if not valid:
        raise ValueError(label)


def unpack(text, name, size, width, chunk=4096):
    result = []
    fields = re.findall(r'(?m)^private def ' + name + r'(\d*)Data : ℕ := 0x([a-f0-9]+)$', text)
    require(len(fields) == (size + chunk - 1) // chunk, name)
    for i, (part, src) in enumerate(fields):
        require(part == (str(i) if chunk < size else ''), name)
        x = int(src, 16)
        for _ in range(min(chunk, size - len(result))):
            result.append(x % (1 << width))
            x >>= width
        require(not x, name)
    return result


def sieve(n):
    small = list(range(n + 1))
    for p in range(2, isqrt(n) + 1):
        if small[p] == p:
            for v in range(p * p, n + 1, p):
                small[v] = min(p, small[v])
    return small


def sparse_schedule(text):
    spec = re.findall(r'(?m)^private def logbook : Ledger := ⟨(\d+), (\d+), (\d+), clockAt, numberAt⟩$', text)
    require(spec == [('12207', '6703470', '2589')], 'unexpected schedule dimensions')
    n, stop, bound = map(int, spec[0])
    t = unpack(text, 'clockAt', n, 23)
    v = unpack(text, 'numberAt', n, 23)
    require(t[0] == v[0] == 1 and t[-1] == stop, 'endpoints')
    require(all(i < j for i, j in zip(t, t[1:])), 'positions')
    require(len(set(v)) == n and min(v) > 0, 'distinct terms')
    require(bound == isqrt(stop), 'factor bound')
    return t, v, bound


def check_rows(t, v, bound):
    """Check that the recorded numbers are available when selected."""
    fac = sieve(bound)
    divs = defaultdict(list)
    for i, x in enumerate(v):
        require(x <= bound or x < t[i], ('large term', i))
        a = x
        for p in range(2, isqrt(x) + 1):
            if a % p:
                continue
            divs[p].append(i)
            while a % p == 0:
                a //= p
            if a == 1:
                break
        if a > 1:
            require(a <= bound, ('factor bound', i))
            divs[a].append(i)
    for p in range(2, bound + 1):
        if fac[p] != p:
            continue
        rows = divs[p]
        require(rows and v[rows[0]] == p, ('first multiple', p))
        j = rows[0]
        require(t[j] == j + 1 and max(v[:j]) < p, ('first prime', p))
        for a, b in zip(rows, rows[1:]):
            require(t[b] > t[a] + v[b], ('blocked choice', a, b))
    return divs


def check_exclusions(t, v, divs):
    """Rebuild interval coverage without reading any of the Lean gap hints.

    For d = p*k, an occurrence at time a of a multiple of p blocks d
    until a+d. Only gaps longer than d need inspection. Once d is used
    no further occurrence is possible. Duplicate composite tests with
    a different small divisor are harmless.
    """
    loc = dict(zip(v, t))
    checks = 0
    for p, rows in divs.items():
        # The first multiple is the prime itself, already present by
        # time p. Every relevant composite has d >= p*p > p.
        require(t[rows[0]] <= p, ('prime appeared late', p))
        for a, b in zip(rows, rows[1:] + [len(t) - 1]):
            for d in range(p * p, t[b] - t[a], p):
                if loc.get(d, t[-1] + 1) <= t[a]:
                    continue
                pos = t[a] + d + 1
                while pos <= t[b]:
                    checks += 1
                    k = bisect_left(t, pos)
                    if k < len(t) and t[k] == pos and v[k] <= d:
                        if v[k] == d:
                            break
                        pos += 1
                        continue
                    # Search backwards only as far as the left edge of
                    # the relevant coprimality window.
                    while k and t[k - 1] + d >= pos and gcd(v[k - 1], d) == 1:
                        k -= 1
                    require(k and t[k - 1] + d >= pos, ('unblocked', d, pos))
                    pos = t[k - 1] + d + 1
    return checks


def check_runs(text, t, v):
    indices = unpack(text, 'indexFor', 409, 14)
    for length, i in enumerate(indices, start=344):
        require(i + 1 < len(t) and t[i + 1] - t[i] == length + 1 and
                v[i] < t[i] and 1 < v[i + 1] <= t[i], ('length', length))
    require(t[indices[542 - 344] + 1] == t[-1], 'last witness')
    return len(indices)


def witnesses(text, t, v):
    """Return one pair of bounding composites for each proved length."""
    for length, i in enumerate(unpack(text, 'indexFor', 409, 14), start=344):
        yield length, t[i], v[i], t[i + 1], v[i + 1]


def compare_older(path, t, v):
    raw = path.read_bytes()
    require(sha1(f'blob {len(raw)}\0'.encode() + raw).hexdigest() == OLD, 'earlier Git blob')
    text = raw.decode()
    old = list(zip(unpack(text, 'clockAt', 4308, 21, 4308),
                   unpack(text, 'numberAt', 4308, 21, 4308)))
    require(old == [(i, x) for i, x in zip(t, v) if i <= 1124992 and (x <= 1061 or x < i)],
            'earlier prefix')


def compare_oeis(path, t, v, bound):
    data = path.read_bytes()
    require(sha256(data).hexdigest() == BFILE, 'unexpected A381019 b-file')
    fac = sieve(101873)
    larger = (x for x in range(bound + 1, len(fac)) if fac[x] == x)
    rows = dict(zip(t, v))
    lines = data.decode().splitlines()
    require(len(lines) == 10000, 'expected 10000 published terms')
    for i, line in enumerate(lines, start=1):
        x = rows[i] if i in rows else next(larger)
        require(line.split() == [str(i), str(x)], ('published term', i))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof', type=Path, default=DEFAULT)
    parser.add_argument('--earlier', type=Path, help='merged file for lengths 44–343')
    parser.add_argument('--oeis', type=Path, help='OEIS b381019.txt')
    parser.add_argument('--witnesses', type=Path, help='create a new TSV of bounding composites')
    args = parser.parse_args()
    text = args.proof.read_text(encoding='utf-8')
    t, v, bound = sparse_schedule(text)
    divs = check_rows(t, v, bound)
    checks = check_exclusions(t, v, divs)
    count = check_runs(text, t, v)
    if args.earlier:
        compare_older(args.earlier, t, v)
        print('Matched all 4,308 rows from the earlier proof')
    if args.oeis:
        compare_oeis(args.oeis, t, v, bound)
        print('Matched all 10,000 published A381019 terms')
    if args.witnesses:
        with args.witnesses.open('x', encoding='utf-8') as out:
            print('length', 't', 'A(t)', 'u', 'A(u)', sep='\t', file=out)
            for row in witnesses(text, t, v):
                print(*row, sep='\t', file=out)
    print(f'{len(t):,} explicit rows, {checks:,} gap checks, {count} run lengths through 752')


if __name__ == '__main__':
    main()
