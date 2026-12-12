"""Verify all factors needed to exclude small odd orders, including short periods."""
import json
import math
import sys
from pathlib import Path

from flint import fmpz

from search import first_failure


def verify(folder, sign, bound):
    residue, scale, unit = (7, 1, -1) if sign == '-' else (5, 2, 1)
    rows = json.loads((folder / ('2' + sign + '.json')).read_text())['table2' + sign + '_data']
    factors = set()
    for e in range(3, bound + 1, 2):
        m = scale * e
        row = rows[str(m)]
        if math.prod(row) != 2**m + unit:
            raise ValueError((sign, m))
        factors.update(row)
    candidates = {p for p in factors if p >= 97 and p % 8 == residue}
    for p in sorted(candidates):
        if first_failure(p) is None:
            raise ValueError(('survivor', p))
    print(sign, bound, len(factors), 'factors,', len(candidates), 'candidates', flush=True)
    for i, p in enumerate(sorted(factors)):
        if not fmpz(p).is_prime():
            raise ValueError(('composite', p))
        if i % 500 == 0:
            print(i, 'verified, checking', p.bit_length(), 'bits', flush=True)
    print(sign, 'verified', flush=True)


if __name__ == '__main__':
    verify(Path(sys.argv[1]), '-', 1205)
    verify(Path(sys.argv[1]), '+', 1095)
