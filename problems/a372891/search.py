"""Look for short anti-elite cycles using Wu's Cunningham tables."""
import json
import math
import sys
from pathlib import Path


def jacobi(a, n):
    sign = 1
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def first_failure(p):
    # For primes in classes 5 and 7, 16 has odd order. Squaring
    # permutes its cyclic group, so even one failure recurs forever.
    x = 16 % p
    n = 2
    while jacobi(1 + x, p) == 1:
        x = x * x % p
        n += 1
        if x == 16 % p:
            return None
    return n


def factors(folder, sign, residue):
    table = 'table2' + sign + '_data'
    rows = json.loads((folder / ('2' + sign + '.json')).read_text())[table]
    out = set()
    for key, entries in rows.items():
        m = int(key)
        if math.prod(entries) != 2**m + (1 if sign == '+' else -1):
            raise ValueError((sign, m))
        out.update(p for p in entries if p >= 97 and p % 8 == residue)
    return out


if __name__ == '__main__':
    assert first_failure(13) is None and first_failure(103) == 3
    for sign, residue in [('-', 7), ('+', 5)]:
        primes = factors(Path(sys.argv[1]), sign, residue)
        failures = [(first_failure(p), p) for p in sorted(primes)]
        # Independently check the Jacobi results with Euler's criterion.
        for n, p in failures:
            if n is None:
                continue
            for k in range(2, n + 1):
                value = pow(pow(2, 2**k, p) + 1, p // 2, p)
                if value != (1 if k < n else p - 1):
                    raise ValueError(('Euler check', p, k))
        print(sign, len(primes), 'above 4 billion', sum(p > 4*10**9 for p in primes))
        print('survivors', [p for n, p in failures if n is None])
        print('latest failure', max((n, p) for n, p in failures if n))
