"""Check the two arrays and count the exchanges of one point."""
from itertools import product
from pathlib import Path

N = 14
GRID = set(product(range(N), repeat=2))
SQUARES = [
    {(x, y), (x + d, y), (x, y + d), (x + d, y + d)}
    for d in range(1, N)
    for x, y in product(range(N - d), repeat=2)
]


def cells(line):
    rows = list(map(int, line.split()))
    assert len(rows) == N and all(0 <= m < 1 << N for m in rows)
    return {(x, y) for x, y in GRID if rows[y] >> x & 1}


def images(c):
    for _ in range(4):
        yield c
        yield {(N - 1 - x, y) for x, y in c}
        c = {(N - 1 - y, x) for x, y in c}


def validate(p):
    assert len(SQUARES) == 819
    assert len(p) == 112 and not any(s <= p for s in SQUARES)
    costs = []
    exchanges = 0
    for v in GRID - p:
        blocked = [s - {v} for s in SQUARES if s - p == {v}]
        assert blocked
        costs.append(len(blocked))
        exchanges += len(set.intersection(*blocked))
    sizes = [sum(x % 2 == i and y % 2 == j for x, y in p)
             for i, j in product(range(2), repeat=2)]
    print(f"112 points, parity sizes {sizes}, {exchanges} single exchanges")
    print("New squares per insertion", {k: costs.count(k) for k in sorted(set(costs))})


if __name__ == "__main__":
    path = Path(__file__).with_name("boards.txt")
    p, q = map(cells, path.read_text().splitlines())
    validate(p)
    validate(q)
    distance = min(len(p ^ x) for x in images(q))
    assert distance == 88
    print("Minimum symmetric difference", distance)
