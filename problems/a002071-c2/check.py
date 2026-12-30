"""Check the 17 A002071 counts from Ross's published tables. Pass the release ZIP."""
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

COUNTS = (4839, 6040, 7441, 9179, 11134, 13374, 16167, 19507, 23367,
          27949, 33233, 39283, 46166, 54150, 63428, 74007, 86125)
CUTOFFS = (71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151)


def census(path):
    tables = read_tables(path)
    require(PRIMES[19:] == CUTOFFS, 'prime indexing')
    labels = [(x, largest_factor(x * (x + 1))) for x in tables[151]]
    for n, (p, target) in enumerate(zip(CUTOFFS, COUNTS, strict=True), 20):
        picked = [x for x, q in labels if q <= p]
        require(len(picked) == target and picked[0] == 1, (n, p, len(picked)))
        if p in tables:
            require(picked == tables[p], ('archive mismatch', p))

        # Second check on the whole file, filtering the two neighbors separately.
        # When available, compare the subset of a smaller published run too.
        primorial = prod(PRIMES[:n])
        for q in sorted({151, min(q for q in tables if q >= p)}):
            pairs = [x for x in tables[q] if smooth(x, primorial) and smooth(x + 1, primorial)]
            require(picked == pairs, ('pair mismatch', p, q))
        print(n, p, len(picked))


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('Pass the v1.0.2 ZIP from doi:10.5281/zenodo.24830864')
    census(sys.argv[1])
