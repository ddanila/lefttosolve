"""Audit the A213525 obstruction with a sieve independent of Lean's sumset."""
from math import isqrt
from argparse import ArgumentParser
from pathlib import Path


def shift(u, j):
    return 7*u*j - (49*j*j + 15*j)//2


def norm_table(n):
    # Remove numbers whose valuations are odd at inert primes.
    good = bytearray(b"\1") * (n+1)
    good[0] = 0
    sieve = bytearray(b"\1") * (n+1)
    for p in range(2, n+1):
        if not sieve[p]:
            continue
        if p <= isqrt(n):
            sieve[p*p::p] = bytes((n-p*p)//p+1)
        if p % 3 == 2:
            for a in range(p, n+1, p):
                m = a // p
                while m % (p*p) == 0:
                    m //= p*p
                if m % p:
                    good[a] = 0
    return good


LOW = 4194304
HIGH = 7886232
# n, u, q, first level, a, b, c
LATE = [
    (4430354, 1944, 11238, 44, 248, 346, 1042),
    (5202368, 2110, 5797, 48, 52, 827, 895),
    (5729003, 2212, 11185, 44, 124, 751, 1029),
    (6574937, 2371, 9550, 68, 451, 159, 1285),
    (6684182, 2388, 15936, 43, 163, 832, 1092),
]


def polygon(k):
    return k * (7*k-5) // 2


def audit_rows():
    nmax = 7*2600+16+shift(2600, 61)
    good = norm_table(nmax)
    assert sum(good) == 187243
    seen = 0
    missed = []
    late = []
    region = bytearray(HIGH-LOW)
    for u in range(1800, 2601):
        offsets = [shift(u, j) for j in range(u//42+1)]
        for q in range(u*u % 3, 7*u+17, 3):
            num = 7*u*u+14*q-15*u
            assert num % 6 == 0
            n = num // 6
            if n >= LOW:
                seen += 1
            if LOW <= n < HIGH:
                assert not region[n-LOW]
                region[n-LOW] = 1
            # As in the signed proof, only positive norms defeat the
            # obstruction. For q=0, d=0 need not constrain the kernel.
            for j, a in enumerate(offsets):
                if good[q+a]:
                    break
            else:
                missed.append((u, q))
                j = None
            if LOW <= n < HIGH and (j is None or j > 42):
                # For a genuine representation, zero is a norm too.
                assert q > 0
                late.append((n, u, q, j))
    assert seen == 3710141
    assert missed == [(2371, 9550)]
    assert all(region)
    assert late == [(n, u, q, j if 42*j <= u else None) for n, u, q, j, *_ in LATE]
    print(f"{seen} eligible pairs, one obstruction {missed[0]}")
    for n, u, q, j, a, b, c in LATE:
        assert all(not good[q+shift(u, k)] for k in range(j))
        assert good[q+shift(u, j)]
        assert a+b+c == u-7*j
        assert sum(map(polygon, (a, b, c))) == n
        print(f"{n} needs {j} steps, maximum index sum {a+b+c}")
    print(f"Covered {len(region)} consecutive inputs in the new interval.")


def direct_check(table):
    # Three convolutions in the original coordinates. This calculation
    # never uses the norm test or a putative list of exceptions.
    mask = (1 << HIGH) - 1
    values = []
    k = 0
    while polygon(k) < HIGH:
        values.append(polygon(k))
        k += 1
    bits = 1
    for _ in range(3):
        layer = 0
        for p in values:
            layer |= bits << p
        bits = layer & mask
    missing = mask ^ bits
    assert missing.bit_count() == 5282
    assert missing.bit_length() == 1274523
    assert not missing & 1
    if table is not None:
        rows = [tuple(map(int, row.split())) for row in table.read_text().splitlines()
                if row.strip() and not row.startswith("#")]
        assert len(rows) == 5282
        for i, (index, n) in enumerate(rows, 1):
            assert index == i
            assert n == (missing & -missing).bit_length() - 1
            missing &= missing - 1
        assert missing == 0
        print("All 5282 entries agree with the supplied table.")
    print("Threefold sumset checked. Largest exception below 7886232 is 1274522.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, help="OEIS b213525.txt for an entry-by-entry check")
    args = parser.parse_args()
    audit_rows()
    direct_check(args.table)
