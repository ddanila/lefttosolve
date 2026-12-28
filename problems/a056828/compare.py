"""Cross-check the Lean encoding and all 2,916 assignments independently."""

import itertools
import re
from pathlib import Path

HERE = Path(__file__).parent
PRIMES = (11, 23, 31, 41, 43, 47)


def read_rows():
    rows = []
    for line in (HERE / "trials.txt").read_text().splitlines():
        mode, *terms = map(int, line.split())
        assert mode in (21, 22, 51, 52)
        primes = (5 if mode < 50 else 3, *PRIMES)
        assert sorted(set(map(abs, terms))) == list(map(abs, terms))
        assert set(map(abs, terms)) <= set(primes)
        counts = {abs(p): 2 if p > 0 else 1 for p in terms}
        rows.append((mode, *(counts.get(p, 0) for p in primes)))
    lean = (HERE / "Selection.lean").read_text().split("def trials : List Row := [")[1]
    lean = lean.split("]", 1)[0].strip()
    decoded = []
    for line in lean.splitlines():
        m = re.fullmatch(r"⟨(\d\d(?:, [012]){7})⟩,?", line.strip())
        assert m, line
        decoded.append(tuple(map(int, m[1].split(", "))))
    assert rows == decoded
    assert len(set(rows)) == len(rows) == 92
    return rows


def main():
    if not __debug__:
        raise SystemExit("Run Python without -O so assertions are active")
    rows = read_rows()
    count = 0
    indispensable = set()
    for x, y in itertools.product((51, 52), (21, 22)):
        for place in itertools.product(range(3), repeat=len(PRIMES)):
            a = (1, *place)
            b = (2 if x == 51 else 0, *(2 - n for n in place))
            applicable = []
            for i, (mode, *req) in enumerate(rows):
                if mode in (x, y):
                    have = a if mode == x else b
                    if all(u <= v for u, v in zip(req, have, strict=True)):
                        applicable.append(i)
            assert applicable, (x, y, place)
            if len(applicable) == 1:
                indispensable.add(applicable[0])
            count += 1
    assert count == 2916
    assert indispensable == set(range(len(rows)))
    print(f"{len(rows)} matching rows, {count} assignments covered")
    print(f"{len(indispensable)} rows each uniquely cover at least one assignment")


if __name__ == "__main__":
    main()
