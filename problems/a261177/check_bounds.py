"""Cross-check the orbit DP against full signed coordinates on sides 7 and 8."""
import json
from itertools import product
from pathlib import Path

from bounds import Board, norm, orbit, phi


def combine(left, right):
    result = {}
    for (a, b), v in left.items():
        for (x, y), w in right.items():
            total = a+x, b+y
            if total not in result or result[total] < v+w:
                result[total] = v+w
    return result


def check(n, prices, scale):
    board = Board(n)
    coords = range(1-n, n, 2)
    rent = dict(zip(board.cells, prices, strict=True))

    def direct(tree):
        i, children = tree
        cost = {a: scale*board.weights[i]*norm(a)-rent[orbit(*a)]
                for a in product(coords, repeat=2)}
        for d, sub in children:
            tables = {j: direct(t) for j, t in sub.items()}
            for a in cost:
                groups = [{(0, 0): 0}, {(0, 0): 0}]
                for j in range(d, n*n+1, d):
                    k = (j//d) % 2
                    groups[k] = combine(groups[k], {a: 0} if j == i else tables[j])
                even, odd = groups
                if n*n//d >= 4:
                    even = {p: v-scale*phi(2*d)*norm(p) for p, v in even.items()}
                cost[a] += max(v-scale*phi(d)*norm(p) for p, v in combine(even, odd).items())
        return cost

    for tree, (value, _) in zip(board.trees, board.maxima(prices, scale), strict=True):
        if max(direct(tree).values()) != value:
            raise ValueError(f"Side {n}, component rooted at {tree[0]} disagrees")
    print(n, "all component maxima agree")


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('prices.json').read_text())
    for side in (7, 8):
        check(side, data[str(side)], data['scale'])
