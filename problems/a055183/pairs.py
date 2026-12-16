"""Look for pairs of new labels covering counts 1 through D+1."""
from collections import Counter


def find_pair(history, target):
    # Both labels must have had at least target stages since their first report.
    mask = (1 << (target + 1)) - 2
    rows = []
    for v, times in history.items():
        t = times[0]
        if t >= target:
            continue
        skipped = sum(1 << (s-t+r) for r, s in enumerate(times)
                      if s-t+r <= target) & mask
        rows.append((skipped.bit_count(), v, skipped))
    rows.sort()
    for i, (n, v, a) in enumerate(rows):
        for j in range(i+1, len(rows)):
            m, w, b = rows[j]
            if not a & b:
                return v, w, n, m
    return None


def replay(limit):
    counts = {5: 1}
    history = {}
    observed = {}
    for t in range(2*limit):
        reports = Counter(counts.values())
        for v, multiplicity in reports.items():
            if v != 5:
                history.setdefault(v, []).extend([t]*multiplicity)
        for v in counts:
            counts[v] += 1
        for v, multiplicity in reports.items():
            counts[v] = counts.get(v, 0) + multiplicity
        for v, value in counts.items():
            if v != 5 and value <= limit:
                observed[v] = observed.get(v, 0) | (1 << value)
        if (t+1) % 2:
            continue
        target = (t+1)//2
        if target & (target-1) or target < 16:
            continue
        pair = find_pair(history, target)
        if pair:
            v, w, n, m = pair
            full = (1 << (target+1)) - 2
            assert (observed[v] | observed[w]) & full == full
            print(target, v, w, history[v][0], history[w][0], n, m, flush=True)
        else:
            print(target, 'no pair', flush=True)


if __name__ == '__main__':
    replay(1024)
