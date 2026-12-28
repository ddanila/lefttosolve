"""Recheck the finite certificate in minho1511's width-ten archive.

No third-party code or network access required. See README.md for data URLs.
"""

import argparse
import hashlib
import math
import struct
import subprocess
import tempfile
import zipfile
from pathlib import Path

MOD = 65521
D = 92890
N = 185900
ARCHIVE = '65cfca97d13d232ac65f8bdc434500eef4d754fa367d64eaf67b3eb7d9b1d910'
TERMS = '7607ac821cb70a97a6c8e2165b7d577f6fd2590f0b90ce436a67b621d1706df2'
DENOM = '4370c098d149e1012600e17b91ba11cc8169b326b1d7db77bc8611e230855241'


def require(value, message):
    if not value:
        raise ValueError(message)


def words(data, n):
    require(len(data) == n * 2, 'wrong length')
    result = struct.unpack(f'<{n}H', data)
    require(max(result) < MOD, 'invalid residue')
    return result


def multiply(x, y):
    """Exact convolution by integer multiplication, reducing after unpacking."""
    require(min(len(x), len(y)) * (MOD - 1) ** 2 < 2**56, 'possible carry')

    def pack(a):
        return int.from_bytes(b''.join(c.to_bytes(7, 'little') for c in a), 'little')

    nbytes = 7 * (len(x) + len(y) - 1)
    raw = (pack(x) * pack(y)).to_bytes(nbytes, 'little')
    return [int.from_bytes(raw[i:i + 7], 'little') % MOD for i in range(0, nbytes, 7)]


def check_polynomials(s, q, u, v):
    require(len(s) == N and N >= 2 * D, 'wrong observation window')
    require(len(q) == D + 1 and q[0] == 1 and q[D] == 1, 'wrong denominator')
    product = multiply(s, q)
    require(not any(product[D:N]), 'Padé mismatch')
    p = product[:D]
    require(p[92870] and not any(p[92871:]), 'wrong numerator degree')
    # Keeping zero padding allows checking every coefficient without truncation.
    a, b = multiply(u, p), multiply(v, q)
    for i in range(max(len(a), len(b))):
        x = a[i] if i < len(a) else 0
        y = b[i] if i < len(b) else 0
        require((x + y) % MOD == int(i == 0), f'Bézout mismatch at {i}')
    return 92870, len(q) - 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('reference', type=Path)
    parser.add_argument('transfer', type=Path)
    args = parser.parse_args()
    require(all(MOD % i for i in range(2, math.isqrt(MOD) + 1)), 'composite modulus')
    require(hashlib.sha256(args.archive.read_bytes()).hexdigest() == ARCHIVE, 'archive changed')
    with zipfile.ZipFile(args.archive) as z:
        terms = z.read('terms-65521.u16')
        denominator = z.read('denominator-65521.u16')
        require(hashlib.sha256(terms).hexdigest() == TERMS, 'wrong sequence digest')
        require(hashlib.sha256(denominator).hexdigest() == DENOM, 'wrong denominator digest')
        s, q = words(terms, N), words(denominator, D + 1)
        u = words(z.read('bezout-p-65521.u16'), D)
        v = words(z.read('bezout-q-65521.u16'), D - 20)
    rows = []
    for line in args.reference.read_text().splitlines():
        if line.strip() and not line.lstrip().startswith('#'):
            i, t = map(int, line.split())
            rows.append((i, t % MOD))
    require(rows[:176] == list(enumerate(s[:176])), 'wrong OEIS prefix')
    print('OEIS entries 0 through 175 match.', flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'terms'
        path.write_bytes(terms)
        subprocess.run([args.transfer.resolve(), path], check=True)
    deg_p, deg_q = check_polynomials(s, q, u, v)
    print(f'Padé through degree {N - 1}, degrees {deg_p} and {deg_q}, Bézout identity OK.')


if __name__ == '__main__':
    main()
