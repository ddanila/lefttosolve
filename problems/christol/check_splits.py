"""Check the direct triplication and two-upper-parameter split obstructions."""
from itertools import combinations
from math import gcd
from pathlib import Path
import re

table = Path(__file__).with_name("README.md").read_text()
rows = re.findall(r"^\| (A\d+) \| (\d+) \| (\d+), (\d+), (\d+) \| (\d+) ", table, re.M)
assert len(rows) == 12
for name, *data in rows:
    d, a, b, c, lower = map(int, data)
    upper = [a, b, c]
    assert len({3 * x % d for x in upper}) > 1
    units = [k for k in range(1, d) if gcd(k, d) == 1]
    witnesses = []
    for x, y in combinations(upper, 2):
        bad = [k for k in units if k * lower % d < min(k * x % d, k * y % d)]
        assert bad, (name, x, y)
        witnesses.append(bad[0])
    print(name, *witnesses)
