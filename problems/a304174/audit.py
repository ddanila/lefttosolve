"""Direct audit of A304174. Cache total counts for smaller inputs."""

import re
from array import array
from fractions import Fraction
from pathlib import Path

N = 2**22
GOAL = Fraction(2**61, 3**32 * 993)
MAX = Fraction(2**104, 3**52 * 2_505_337)
FILE = Path(__file__).resolve().parents[2] / "proofs/oeis-a304174.R1.H2.R1.H2.R2.H1.lean"


def weights():
    """Compute ceilings from integer bit lengths and test every split."""
    assert MAX < Fraction(1_252_992, 1_000_000)
    assert (1-MAX/GOAL) * 3*N > Fraction(15101, 10) + Fraction(3, 2)
    assert MAX * (1+Fraction(1, 3*2774)) < GOAL
    assert (4 << 5432) < 5*6**2093*2_796_203
    l, r = [0], [0]
    for k in range(1, 2094):
        power = 3**k
        lo = power.bit_length()
        hi = (power*5001//5000).bit_length()-1
        assert lo == 1 + k*158496250//100000000
        assert hi == (k*158496251+28900)//100000000
        l.append(l[-1] + (power*1_000_200 >> lo) + 1)
        r.append(r[-1] + (1_000_000 << hi)//power + 1)
        assert l[-1] <= 721500*k + 263000
        assert r[-1] <= 721500*k + 827000
    worst, pivot = max((l[i]+1_000_000+r[2090-i], i) for i in range(2091))
    assert worst <= 1_510_100_000
    print(f"High prefix, largest total in millionths = {worst} at index {pivot}.")


def main():
    weights()
    source = FILE.read_text()
    table, tails = (int(re.search(fr"def {name} : Nat := (0x[\da-f]+)", source)[1], 16)
                    for name in ("tab", "ends"))
    assert table.bit_length() <= 32*2048 and tails.bit_length() <= 20*2048
    for i in range(2048):
        x, t = i+2048, 0
        for _ in range(11):
            if x%2:
                t += 1
                x = 3*x+1
            x //= 2
        assert (table >> (32*i)) % 2**32 == 32*(x-3**t)+t

    halves, triples = (array("H", [0])*N for _ in range(2))
    hits, clocks, ties = [], [], []
    count = 0
    assert MAX < Fraction(9999, 10000)*GOAL
    for n in range(1, N):
        x, h, t = n, 0, 0
        while x > 1 and x >= n:
            if x%2:
                t += 1
                x = 3*x+1
            else:
                h += 1
                x //= 2
            assert h+t <= 600
        h += halves[x]
        t += triples[x]
        halves[n], triples[n] = h, t
        if n < 2048:
            assert (tails >> (20*n)) % 2**20 == 512*h+t
        assert GOAL.denominator << h <= GOAL.numerator * 3**t * n
        if GOAL.denominator << h == GOAL.numerator * 3**t * n:
            ties.append((n,h,t))
        if n%3 == 0:
            continue
        count += 1
        assert 1 << (h+t) <= n << 562
        assert h+t <= 583
        lhs = MAX.denominator << h
        rhs = MAX.numerator * 3**t * n
        assert lhs <= rhs
        if lhs == rhs:
            hits.append((n,h,t))
        if h+t == 583:
            clocks.append((n,h,t))
    assert ties == [(993 << j,61+j,32) for j in range((N//993).bit_length())]
    print(f"Through {N-1}, the record at 993 is matched by {len(ties)} scaled copies including itself.")
    assert count == 2_796_202
    assert hits == [(2_505_337, 104, 52)]
    assert (3_542_887, 366, 217) in clocks
    print(f"Checked {count} starts and both tables.")
    print(f"Residue maximum at {hits}, ratio to 993 = {MAX / GOAL}.")
    print(f"583 steps at {clocks}.")


if __name__ == "__main__":
    main()
