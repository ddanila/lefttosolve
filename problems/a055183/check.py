"""Measure the cumulative lead using multiplicities instead of expanded lists."""
from collections import Counter

counts = {5: 1}
area = 0
for t in range(2401):
    runner = max(5, max(v for x, v in counts.items() if x != 1))
    peak = max(counts.get(1, 0), runner)
    if t in (100, 300, 600, 1200, 2400):
        print(t, area, peak, (area - 1) // peak)
    area += peak - runner
    reports = Counter(counts.values())
    counts = {x: counts.get(x, -1) + 1 + reports[x]
              for x in counts.keys() | reports.keys()}
