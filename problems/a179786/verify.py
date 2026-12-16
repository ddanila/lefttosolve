"""Cross-check all emitted suffix minima and the 27 Lean records."""
import ast
from math import isqrt
from pathlib import Path

here = Path(__file__).parent
lean = (here / 'Gap.lean').read_text()
records = ast.literal_eval(lean.split('def records', 1)[1].split(':=', 1)[1].split('lemma record_max', 1)[0].strip())
rows = [tuple(map(int, line.split())) for line in (here / 'records.txt').read_text().splitlines()]
assert len(records) == 27
assert rows[0][0] == 1_000_000_000
assert all(x > u and d > e for (x, _, d), (u, _, e) in zip(rows, rows[1:]))
for x, y, d in rows:
    assert isqrt(x)**2 != x
    assert y == isqrt(x**7)
    assert d == x**7 - y*y
assert [(x, d) for x, _, d in reversed(rows[-27:])] == records
print('Smallest gap beyond the last listed base:', rows[-28])
