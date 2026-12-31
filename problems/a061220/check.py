#!/usr/bin/env python3
"""Check Wijaya v1.0 and independently compute S_n character tables via Jacobi–Trudi."""
from collections import Counter
from functools import cache
from hashlib import sha256
from math import factorial, prod
from pathlib import Path
import re
import sys


def verify_files(root, lean):
    assert sha256(lean.read_bytes()).hexdigest() == (
        '392a8307019ff2c08af29ff8a1298d700bca4ab62a67ae0199798317ebe6bfc6')
    manifest = (root / 'code/verification_log.txt').read_bytes()
    assert sha256(manifest).hexdigest() == (
        '6df57c45e12257c62c088c9bfdfa90f0a9087d6611ac423364028e18b31f8890')
    assert sha256((root / 'README.md').read_bytes()).hexdigest() == (
        '20d1884cca52aecaeff291766dd8196cd72e02e20fcdb1af9ce6073963a44672')
    files = re.findall(r'^([0-9a-f]{64})  (\S+)$', manifest.decode(), re.M)
    assert len(files) == 31
    missing = set()
    normalized = Counter()
    for digest, name in files:
        p = root / name
        if not p.exists():
            missing.add(name)
            continue
        data = p.read_bytes()
        if name == 'README.md':
            assert sha256(data).hexdigest() != digest
            continue
        if name.startswith(('data/', 'logs/')):
            data = data.replace(b'\r\n', b'\n').replace(b'\n', b'\r\n')
        assert sha256(data).hexdigest() == digest, name
        normalized[name.split('/')[0]] += 1
    assert missing == {'paper/manuscript.log', 'STAGE_B_LITERATURE_BASELINE.md',
                       'arxiv/oeis-a061220-sn-least-character-arxiv.tar.gz',
                       'arxiv/oeis-a061220-sn-least-character-arxiv.zip'}
    assert normalized == dict(code=6, data=3, logs=15, paper=2)
    print('Verified six programs, three inputs, fifteen logs, PDF and TeX.')
    print('Four ancillary files absent and README different as documented.')


def partitions(n, cap):
    if n == 0:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def schur(shape):
    """Expand det(h_(shape[i]-i+j)). Omit h_0 and discard negative indices."""
    length = len(shape)

    @cache
    def terms(columns):
        i = length - columns.bit_count()
        if not columns:
            return {(): 1}
        out = Counter()
        for j in range(length):
            if not (columns >> j) & 1:
                continue
            r = shape[i] - i + j
            if r < 0:
                continue
            sign = (-1) ** ((columns & ((1 << j) - 1)).bit_count())
            for key, value in terms(columns ^ (1 << j)).items():
                monomial = tuple(sorted((*key, r), reverse=True)) if r else key
                out[monomial] += sign * value
        return {key: v for key, v in out.items() if v}
    result = terms((1 << length) - 1)
    terms.cache_clear()
    return result


@cache
def fixed(cycles, blocks):
    """Count partitions into labeled blocks fixed by a permutation of this type."""
    if not cycles:
        return int(not blocks)
    c = cycles[0]
    total = 0
    for j, b in enumerate(blocks):
        if b < c:
            break
        rest = blocks[:j] + blocks[j + 1:]
        if b > c:
            rest = tuple(sorted((*rest, b - c), reverse=True))
        total += fixed(cycles[1:], rest)
    return total


def check_tables():
    expected = {3: {(3,)}, 4: {(2, 2), (3,), (4,)}, 5: {(2, 2)}, 6: {(2, 2, 2)}}
    minima, entries, products = [], 0, 0
    for n in range(2, 15):
        types = list(partitions(n, n))
        polys = [schur(shape) for shape in types]
        columns = {}
        for mu in types:
            column = [sum(v * fixed(mu, blocks) for blocks, v in poly.items())
                      for poly in polys]
            counts = Counter(mu)
            centralizer = prod(k**m * factorial(m) for k, m in counts.items())
            assert sum(v * v for v in column) == centralizer
            for other in columns.values():
                assert sum(a * b for a, b in zip(column, other)) == 0
            columns[mu] = column
        assert min(columns[(1,) * n]) > 0
        low = min(map(min, columns.values()))
        ties = {tuple(a for a in mu if a > 1)
                for mu in types if min(columns[mu]) == low}
        assert ties == {(2,)} | expected.get(n, set()), (n, low, ties)
        if n >= 7:
            assert max(abs(v) for mu in types if mu[0] > 1 for v in columns[mu]) == -low
        minima.append(low)
        entries += len(types)**2
        products += len(types) * (len(types) + 1) // 2
    print('Entries', entries, 'column inner products', products, 'minima', minima)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    if len(sys.argv) not in (1, 3):
        raise SystemExit('Usage: check.py [WIJAYA_ROOT LTS_STATEMENT]')
    if len(sys.argv) == 3:
        verify_files(*map(Path, sys.argv[1:]))
    check_tables()
