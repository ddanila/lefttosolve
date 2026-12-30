"""Verify the ten A181471 counts from the published lists. Pass the original release ZIP."""
from collections import defaultdict
from math import prod
from pathlib import Path
from runpy import run_path
import sys

shared = run_path(str(Path(__file__).resolve().parents[1] / 'a145606-c2' / 'check.py'))
PRIMES = shared['PRIMES']
read_tables = shared['read_tables']
largest_factor = shared['largest_factor']
require = shared['require']
smooth = shared['smooth']
EXPECTED = (2371, 2734, 3360, 4022, 4637, 5575, 6424, 7268, 8351, 9661)


def check_counts(path):
    odd = read_tables(path)
    even = read_tables(path, even=True)
    require(PRIMES[23:33] == (89, 97, 101, 103, 107, 109, 113, 127, 131, 137), 'prime indices')
    # The odd part uses x = 2b+1 with (x-1)(x+1) = 4b(b+1).
    records = {q: sorted([2*b + 1 for b in odd[q]] + even[q]) for q in odd}
    for q, xs in records.items():
        require(len(xs) == len(set(xs)) and xs[0] == 2, q)
        require(all(k % 2 == 0 for k in even[q]), q)
    require(len(records[151]) == 104164, 'full census')
    classes = defaultdict(list)
    for k in records[151]:
        classes[largest_factor(k*k - 1)].append(k)
    for q, xs in records.items():
        require(sorted(k for p in PRIMES if p <= q for k in classes[p]) == xs, q)
    # Independent factor test on the 137 run using k-1 and k+1 separately.
    for n, expected in enumerate(EXPECTED, 24):
        p = PRIMES[n - 1]
        bound = prod(PRIMES[:n])
        direct = [k for k in records[137] if k % p in (1, p-1)
                  and smooth(k - 1, bound) and smooth(k + 1, bound)]
        require(classes[p] == direct and len(direct) == expected, n)
        even_count = sum(k % 2 == 0 for k in direct)
        print(n, p, expected - even_count, even_count, len(direct))


if __name__ == '__main__':
    check_counts(sys.argv[1])
