"""Check Ross's archived smooth numbers. Usage: python3 check.py path/to/release.zip"""
from collections import defaultdict
from hashlib import sha256
from math import gcd, prod
from pathlib import Path
import sys
from zipfile import ZipFile

# DOI 10.5281/zenodo.24830864 is the v1.0.2 software deposit.
ARCHIVE = '571de9b1a417445bba5aa0f1a032537ff5499013a7f345879a5b98c395c30d37'
PREFIX = 'michaelmross-grimm-minimal-repair-5faf962/shortblock/extension/'
# Ross, §10, Table 3 and the two digests immediately following it.
RUNS = {137: (16, 464, 2123757396611, 54150, 11371),
        151: (64, 542, 19912191492696, 86125, 18039)}
PAIR_HASH = 'd0d7204f1968c3aa7bfd470b9247cbfe74d5ee20be964a7f572d534ca4f499fa'
EVEN_HASH = 'cba2dd8f16ff9fdbfa509f79a3f98c0e39381ccf65b4a53a0f206778ec8fce9b'
PRIMES = tuple(p for p in range(2, 152) if all(p % j for j in range(2, p)))
MAXIMA = (90550606380841216610, 205142063213188103639, 53234795127882729824,
          4114304445616636016031, 124225935845233319439173)


def require(ok, label):
    if not ok:
        raise ValueError(label)


def verify_run(archive, q):
    """Sum the published per-part metadata. This does not repeat the Pell sweep."""
    parts, cap, convergents, pairs, evens = RUNS[q]
    count = sum(p <= q for p in PRIMES)
    kernels = 1 << count
    totals = defaultdict(int)
    for k in range(parts):
        part = f'{k}of{parts}'
        path = f'results/sweeps/runs{q}/s{q}.p{part}.summary'
        row = dict(t.split('=', 1) for t in archive.read(PREFIX + path).decode().split())
        require((int(row['Q']), int(row['cap']), row['part']) == (q, cap, f'{k}/{parts}'), path)
        require(int(row['kernels']) == kernels // parts - (k == 0), path)
        for key in ('kernels', 'convergents', 'twin_records', 'even_records'):
            totals[key] += int(row[key])
    require(tuple(totals.values()) == (kernels - 1, convergents, pairs, evens), totals)


def read_tables(path, even=False):
    """Read only fixed archive members. Confirm every digest before interpreting the data."""
    require(sha256(Path(path).read_bytes()).hexdigest() == ARCHIVE, 'release SHA-256')
    with ZipFile(path) as z:
        prefix = PREFIX + 'data/'
        expected = {name: h for h, name in (s.split() for s in z.read(prefix + 'SHA256SUMS').decode().splitlines())}
        require(expected['smooth151_pairs.txt'] == PAIR_HASH and
                expected['smooth151_evenX.txt'] == EVEN_HASH, 'printed digests')
        for q in RUNS:
            verify_run(z, q)
        tables = {}
        for q in (109, 137, 151):
            name = f'smooth{q}_' + ('evenX' if even else 'pairs') + '.txt'
            data = z.read(prefix + name)
            require(sha256(data).hexdigest() == expected[name], name)
            values = list(map(int, data.splitlines()))
            require(values[0] > 0 and values == sorted(set(values)), name)
            count = {109: (27949, 5868), 137: (54150, 11371), 151: (86125, 18039)}[q][even]
            require(len(values) == count, name)
            tables[q] = values
        return tables


def largest_factor(n):
    """Independent of all archived factorization and smoothness routines."""
    require(n >= 1, n)
    highest = 1
    for p in PRIMES:
        while n % p == 0:
            n //= p
            highest = p
        if n == 1:
            return highest
    raise ValueError(f'not 151-smooth, remaining cofactor {n}')


def smooth(n, primorial):
    """Remove small prime factors in groups using a gcd with the primorial."""
    if n <= 0:
        return False
    while n > 1:
        d = gcd(n, primorial)
        if d == 1:
            return False
        n //= d
    return True


def check_maxima(path):
    tables = read_tables(path)
    require(PRIMES[27:33] == (107, 109, 113, 127, 131, 137), 'prime indices')
    buckets = defaultdict(list)
    for b in tables[151]:
        q = largest_factor(b * (b + 1))
        buckets[q].append(b)
    for q, table in tables.items():
        subset = sorted(b for p in PRIMES if p <= q for b in buckets[p])
        require(subset == table, f'complete match at {q}')
    for n, expected in enumerate(MAXIMA, 29):
        p, q = PRIMES[n-2:n]
        # Independent check on the smaller 137-smooth list. A pair first
        # appears at q when q divides a member and both are q-smooth.
        limit = prod(PRIMES[:n])
        direct = [b for b in tables[137] if (b % q == 0 or (b + 1) % q == 0)
                  and smooth(b, limit) and smooth(b + 1, limit)]
        require(buckets[q] == direct and max(direct) == expected, n)
        require(all(p < q and b * (b + 1) % q == 0 for b in direct), n)
        print(n, p, q, len(direct), max(direct))


if __name__ == '__main__':
    check_maxima(sys.argv[1])
