"""Check the reported runs by direct minimization, without the sieve criterion."""
from math import isqrt
from pathlib import Path


def semi(m):
    return min(d + m//d for d in range(1, isqrt(m)+1) if m % d == 0)


listed = [1, 5, 13, 37, 122, 3004, 26283, 53411, 109453, 4117156, 16831081]
records = Path(__file__).with_name('records.txt').read_text().splitlines()
assert len(records) >= len(listed)
for n, line in enumerate(records, 1):
    length, start = map(int, line.split())
    assert length == n and start >= 1
    if n <= len(listed):
        assert start == listed[n-1]
    values = [semi(start+i) for i in range(n)]
    assert all(x > y for x, y in zip(values, values[1:]))
    print(n, start, *values)
