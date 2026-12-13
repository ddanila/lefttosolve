"""Finite checks for the dyadic block and periodic-word arguments."""
from pathlib import Path
import sys


def val(x):
    assert x
    return (x & -x).bit_length() - 1


def blocks(reference):
    # Independently enumerate every entry with H scaled by 2^s and D by 4^s.
    h = d = 0
    modulus = 1 << (2*max(reference) + 2)
    last = 1
    for s in range(max(reference)):
        h, d = (2*h) % modulus, (4*d) % modulus
        exceptional = []
        best = 2*s
        for m in range(1 << s, 2 << s):
            t = val(m)
            term = pow(m >> t, -1, modulus) << (s-t)
            d = (d + h*term) % modulus
            h = (h + term) % modulus
            assert h % 2
            if not s:
                continue
            v = val(d) if d else 2*s+1
            if v > s:
                exceptional.append(m)
            best = min(best, max(0, 2*s-v))
        if s:
            assert len(exceptional) == 1 and exceptional[0]//2 == last
            last = exceptional[0]
            assert reference[s+1] == best
    print(len(reference), 'block minima matched. Last exceptional index', last)


def periods(bits, limit):
    # O(z) modulo 2^bits depends only on z modulo 2^bits.
    mod = 1 << bits
    table = [0]
    for j in range(1, mod):
        table.append((table[-1] + pow(2*j-1, -1, mod)) % mod)
    count = zeros = peak = 0
    for k in range(2, limit+1):
        den = (1 << k)-1
        inverse = pow(den, -1, mod)
        for word in range(1, den):
            r = word
            total = 0
            for i in range(k):
                bit = 2*r // den
                z = (bit*den - r) * inverse % mod
                total = (total + (table[z] << i)) % mod
                r = 2*r - bit*den
                count += 1
                if total:
                    peak = max(peak, val(total))
                else:
                    zeros += 1
            assert r == word
    print(count, 'periodic prefixes,', zeros, 'unresolved at', bits, 'bits, peak resolved valuation', peak)


if __name__ == '__main__':
    data = [line.split() for line in Path(sys.argv[1]).read_text().splitlines()
            if line.strip() and not line.startswith('#')]
    blocks({int(i): int(a) for i, a in data if int(i) <= 22})
    periods(18, 10)
