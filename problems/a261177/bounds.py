"""Exact upper certificates for the Delacorte numbers, OEIS A261177."""
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import product
from math import gcd
from pathlib import Path
import json

RECORDS = [0, 0, 10, 180, 1392, 6149, 21350, 57192, 137617, 298864, 593378,
           1101739, 1936342, 3216080]


def orbit(x, y):
    return tuple(sorted((abs(x), abs(y))))


def norm(u):
    return u[0]**2 + u[1]**2


@lru_cache(None)
def phi(d):
    return sum(gcd(i, d) == 1 for i in range(1, d+1))


@lru_cache(None)
def sums(a, b):
    """All possible orbits of a vector sum, up to square symmetry."""
    x, y = a
    return {orbit(x+i*u, y+j*v) for u, v in (b, b[::-1])
            for i, j in product((-1, 1), repeat=2)}


@lru_cache(None)
def distance(a, b):
    # Minimum squared length of a sum, by opposite signs and sorted sizes.
    return (a[0]-b[0])**2 + (a[1]-b[1])**2


def merge(left, right):
    """Best net score and orbit indices for each possible vector sum."""
    result = {}
    for a, (x, xs) in left.items():
        for b, (y, ys) in right.items():
            score = x+y
            for z in sums(a, b):
                if z not in result or result[z][0] < score:
                    result[z] = score, xs+ys
    return result


class Board:
    def __init__(self, n):
        size = n*n
        # Preserve the component decomposition used by the small-board search.
        limit = 5 if n >= 7 else 4
        coords = range(1-n, n, 2)
        self.counts = Counter(orbit(x, y) for x, y in product(coords, repeat=2))
        self.cells = sorted(self.counts)
        self.weights = {i: 0 for i in range(1, size+1)}
        self.floor = self.radial_floor = 0
        edges = defaultdict(list)
        for d in range(1, size//2+1):
            m = size//d
            for i in range(d, size+1, d):
                self.weights[i] += m*phi(d)
            minimum = 2*phi(d) if n % 2 == 0 and m % 2 else 0
            self.radial_floor += minimum
            if m > limit:
                self.floor += minimum
                continue
            if m == 2 and d % 2 == 0 and size//(d//2) <= limit:
                # The larger factor includes this two-label penalty.
                continue
            for i in range(d, size+1, d):
                edges[i].append(d)

        # A tree alternates between labels and divisor factors. Check the
        # forest property explicitly at construction, before doing any DP.
        seen = set()

        def tree(i, parent=None):
            if i in seen:
                raise ValueError("Cycle in divisor factors")
            seen.add(i)
            children = []
            for d in edges[i]:
                if d != parent:
                    children.append((d, {j: tree(j, d) for j in range(d, size+1, d) if j != i}))
            return i, children

        self.trees = [tree(i) for i in self.weights if i not in seen]

    def radial(self):
        radii = sorted(norm(c) for c in self.counts.elements())
        return (sum(w*r for w, r in zip(sorted(self.weights.values()), radii))-self.radial_floor)//4

    def maxima(self, prices, scale):
        def solve(node):
            i, children = node
            costs = {c: (scale*self.weights[i]*norm(c)-prices[k], (k,))
                     for k, c in enumerate(self.cells)}
            for d, subtrees in children:
                tables = {j: solve(child) for j, child in subtrees.items()}
                if len(tables) == 1:
                    other = next(iter(tables.values()))
                elif len(tables) == 2:
                    other = merge(*tables.values())
                else:
                    # Even multiples form the nested pair for divisor 2d.
                    # If the parent is even, charge that penalty at the
                    # final join. Otherwise charge it on the other side.
                    parity = (i//d) % 2
                    same, opposite = [], []
                    for j, table in tables.items():
                        group = same if (j//d) % 2 == parity else opposite
                        group.append(table)
                    partner = reduce(merge, same)
                    other = reduce(merge, opposite)
                    if parity == 1:
                        other = {c: (v-scale*phi(2*d)*norm(c), ids)
                                 for c, (v, ids) in other.items()}
                    coefficient = scale*phi(2*d) if parity == 0 else 0
                    joined = {}
                    for a, (x, xs) in costs.items():
                        for b, (y, ys) in partner.items():
                            for c in sums(a, b):
                                val = x+y-coefficient*norm(c)
                                if (a, c) not in joined or joined[a, c][0] < val:
                                    joined[a, c] = val, xs+ys
                    best = {}
                    for c in {c for a, c in joined}:
                        best[c] = max((v-scale*phi(d)*distance(c, z), ids)
                                      for z, (v, ids) in other.items())
                    out = {}
                    for (a, c), (v, ids) in joined.items():
                        w, js = best[c]
                        if a not in out or out[a][0] < v+w:
                            out[a] = v+w, ids+js
                    costs = out
                    continue
                for a, (x, xs) in costs.items():
                    y, ys = max((v-scale*phi(d)*distance(a, c), ids)
                                for c, (v, ids) in other.items())
                    costs[a] = x+y, xs+ys
            return costs
        return [max(solve(t).values()) for t in self.trees]

    def upper(self, prices, scale):
        if type(scale) is not int or scale < 1 or len(prices) != len(self.cells):
            raise ValueError("Invalid price scale or count")
        if not all(type(p) is int for p in prices):
            raise ValueError("Nonintegral prices")
        value = sum(p*self.counts[c] for p, c in zip(prices, self.cells))-scale*self.floor
        return (value+sum(v for v, _ in self.maxima(prices, scale)))//(4*scale)


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('prices.json').read_text())
    for n in range(2, 14):
        board = Board(n)
        bound = board.upper(data[str(n)], data['scale'])
        print(n, RECORDS[n], board.radial(), bound, bound-RECORDS[n])
        if not RECORDS[n] <= bound <= board.radial():
            raise ValueError(n)
