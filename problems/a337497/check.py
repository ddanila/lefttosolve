"""Read records.cpp output. Check record values and rigorous log margins."""
from math import isqrt
import sys

D = 10**18


def small(a, b):
    # For 1 <= a/b <= 2, log(a/b) = 2 atanh((a-b)/(a+b)).
    assert b <= a <= 2*b
    u, v = a-b, a+b
    lower = sum(2*D*u**j // (j*v**j) for j in range(1, 48, 2))
    # 24 roundings cost <24 units, then the geometric tail costs <1.
    assert 9*D < 4*3**49
    return lower, lower+25


def logs(a, b=1):
    assert a >= b > 0
    m = 0
    while a > 2*b:
        b *= 2
        m += 1
    return tuple(m*x+y for x, y in zip(small(2, 1), small(a, b)))


def hit(k, b):
    while k:
        k, digit = divmod(k, b)
        if digit == b-1:
            return True
    return False


def direct(k):
    # Split the bases at floor(sqrt(k))+1. Count the larger bases
    # by their complementary divisors, even when k+1 is a square.
    r = isqrt(k)+1
    return sum(hit(k, b) for b in range(2, r+1)) + sum(
        (k+1) % j == 0 for j in range(1, (k+1)//(r+1)+1))


rows = [tuple(map(int, line.split())) for line in sys.stdin]
prefix = []
record = 0
for k in range(1, 1001):
    n = sum(hit(k, b) for b in range(2, k+2))
    if n > record:
        prefix.append((k, n))
        record = n
assert [p for p in rows if p[0] <= 1000] == prefix
assert rows[-1] == (86486399, 787)
assert all(a < c and b < d for (a, b), (c, d) in zip(rows, rows[1:]))
upper_root = isqrt(2*D*D)+1
margins = []
for k, n in rows:
    assert direct(k) == n
    if n < 3:  # n=1 excluded, n=2 gives a real power below one
        continue
    y = logs(n)[1]
    z = logs(y, D)[1]
    gap = logs(k)[0]*D**2 - upper_root*y*z
    assert gap > 0, (k, n)
    margins.append((gap, k, n))
gap, k, n = min(margins)
print(len(rows), "records. Smallest certified log margin at", k, n,
      "exceeds", gap*1000000//D**3, "millionths.")
