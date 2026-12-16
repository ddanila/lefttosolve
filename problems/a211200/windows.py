"""Construct (with --find) or verify prime witnesses for A211200 R1.H2.R1.H2."""
import json
from pathlib import Path
import sys

from flint import arb, ctx

def window(m):
    ctx.prec = 9000
    gamma = arb.const_euler()
    x = ((m / gamma.exp()).exp() - gamma).exp()
    return x, x + m * x.sqrt() * x.log() / 2

def bounds(m):
    x, y = window(m)
    return int(x.ceil().unique_fmpz()), int(y.floor().unique_fmpz())

def find(m):
    import gmpy2 as g
    low, high = bounds(m)
    a = (high.bit_length() + 1) // 2
    F = 1 << a
    for k in range((low-2)//F + 1, (high-1)//F + 1):
        p = g.mpz(k*F+1)
        if not g.is_probab_prime(p, 1):
            continue
        for w in range(2, 100):
            if pow(w, (p-1)//2, p) == p-1:
                return [m, a, k, w]
    raise ValueError(m)

def verify(row):
    m, a, k, w = row
    if not (a > 0 and k > 0):
        raise ValueError(row)
    F = 1 << a
    p = k*F + 1
    x, y = window(m)
    if not (x < p and arb(p) < y and F*F > p):
        raise ValueError(row)
    if pow(w, (p-1)//2, p) != p-1:
        raise ValueError(row)
    print(m, len(str(p)), 'digits', a, w, flush=True)

if __name__ == '__main__':
    path = Path(__file__).with_name('witnesses.json')
    levels = range(7, 16)
    if sys.argv[1:] == ['--find']:
        rows = []
        for m in levels:
            row = find(m)
            verify(row)
            rows.append(row)
        path.write_text(json.dumps(rows, indent=2)+'\n')
    else:
        rows = json.loads(path.read_text())
        if [row[0] for row in rows] != list(levels):
            raise ValueError('incomplete coverage')
        for row in rows:
            verify(row)
