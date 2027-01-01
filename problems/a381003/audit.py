"""Independently replay A381003 using sparse propagation in both directions.

No look-ahead or timeout counts as a rejection. A rejected trial has a
specific conflict. Every accepting state has a finite diagram that extends
by the public theorem extendDiagram in the parent reduction.
"""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import sys


class Diagram:
    def __init__(self):
        self.b = {0: 0}
        self.adj = defaultdict(list)

    def try_value(self, i, d):
        """Close a trial or roll it back if two forced values disagree."""
        stack = [(i, d)]
        trail = []
        while stack:
            x, value = stack.pop()
            if x in self.b:
                if self.b[x] == value:
                    continue
                break
            if value <= 0:
                break
            self.b[x] = value
            left, right = max(0, x - value), x + value
            trail.append((x, left, right))
            self.adj[left].append((right, value))
            self.adj[right].append((left, -value))
            if left in self.b:
                stack.append((right, self.b[left] + value))
            if right in self.b:
                stack.append((left, self.b[right] - value))
            for y, delta in self.adj.get(x, ()):
                stack.append((y, value + delta))
        else:
            return True
        for x, left, right in reversed(trail):
            self.adj[left].pop()
            self.adj[right].pop()
            del self.b[x]
        return False

    def audit(self):
        """Check the final diagram directly without the propagation graph."""
        assert self.b[0] == 0
        radius = max(i + d for i, d in self.b.items())
        for i, d in self.b.items():
            if i:
                assert d > 0
                a = self.b.get(max(i - d, 0), 0)
                c = self.b.get(i + d, 0)
                assert c == (0 if d < i and not a else a + d)
        return radius


def sparse():
    # The half sequence is valid. Every forced site must reproduce it.
    tests = 0
    for s in range(1, 257):
        a = Diagram()
        seed = [i for i in range(1, 10) if s >> (i - 1) & 1]
        for i in seed:
            assert a.try_value(i, (i + 1) // 2)
        assert all(v == (i + 1) // 2 for i, v in a.b.items())
        bound = max(seed)
        count = sum(i - (i + 1) // 2 not in a.b or i + (i + 1) // 2 not in a.b
                    for i in seed)
        # Recompute the initial pending count before any insertion.
        initial = set(seed) | {0}
        pending = sum(i - (i + 1) // 2 not in initial or
                      i + (i + 1) // 2 not in initial for i in seed)
        assert count <= pending
        cap = 8 * 3 ** (5 * pending + 4) * ((4 * pending + 6) * 3 ** pending * bound)
        assert a.audit() <= cap + (cap + bound) // 2
        tests += 1
    # Truncated subtraction and an assigned value above the index.
    a = Diagram()
    assert a.try_value(2, 4)
    assert a.b[6] == 4 and a.b[10] == 8
    assert a.audit() == 46
    print(f"{tests} sparse sets and the over-index case passed")


def replay(path):
    raw = Path(path).read_bytes()
    assert sha256(raw).hexdigest() == "df0ba707fd582baf4294729d9215bcb2bd361299c54b1f79512d60b214fb40ab"
    ref = dict(tuple(map(int, row.split())) for row in raw.splitlines() if row.strip())
    assert len(ref) == 10001 and ref[0] == 0
    a = Diagram()
    forced = rejected = largest = 0
    for i in range(1, len(ref)):
        if i in a.b:
            forced += 1
        else:
            d = 1
            while not a.try_value(i, d):
                d += 1
                rejected += 1
            largest = max(largest, d)
        assert a.b[i] == ref[i], (i, ref[i], a.b[i])
    assert all(a.b[i] == ref[i] for i in ref)
    print(f"Matched {len(ref)} terms, {forced} forced positive sites, {rejected} conflicts")
    print(f"Largest free choice {largest}, {len(a.b)} assigned sites, radius {a.audit()}")


if __name__ == "__main__":
    sparse()
    if len(sys.argv) > 1:
        replay(sys.argv[1])
