"""Cross-check the printed A357741 certificate and the Lean window table.

Supply the output of check_rank_windows --through-trillion --cells on stdin.
The output lists (argument, expected semiprime rank) for the independent sieve.
"""
import re
import sys
from pathlib import Path

LEFT, RIGHT = 44666835097, 44714948774
LIMIT = 10**12
HERE = Path(__file__).parent


def read_list(name):
    text = (HERE / "Implication.lean").read_text()
    row = text.split(f"def {name} : List ℕ :=", 1)[1].split("]", 1)[0]
    return [int(i) for i in re.findall(r"\d+", row)]


def collect(lines):
    checks = {}

    def record(x, rank):
        assert 1 <= rank <= x <= LIMIT
        assert checks.setdefault(x, rank) == rank

    hits = []
    left, right = 10**7, LIMIT
    sizes = {5: 0, 7: 0}
    for line in lines:
        if line.startswith("cell "):
            low, high, a, b, ra, rb = map(int, line.split()[1:])
            assert a < b and 1 < ra <= rb and low * rb < a and b < high * ra
            if (low, high) == (5, 7):
                assert a == left and b <= LEFT
                left = b
            else:
                assert (low, high) == (7, 11) and b == right and RIGHT <= a
                right = a
            sizes[low] += 1
            record(a, ra)
            record(b, rb)
        elif " has rank " in line:
            x, rank = map(int, line.split(" has rank "))
            assert x % rank == 0
            hits.append((x, rank))
            record(x, rank)
    assert (left, right) == (LEFT, RIGHT) and sizes == {5: 495, 7: 298}
    assert hits == list(zip(read_list("values"), read_list("ranks"), strict=True))
    assert len(hits) == 17 and sum(x <= 10**7 for x, _ in hits) == 13
    assert 5 * checks[RIGHT] < LEFT and RIGHT < 11 * checks[LEFT]

    # Reuse the actual checkpoint list from the earlier Lean comparison.
    text = (HERE / "RankCover.lean").read_text()
    window = text.split("def windowCells : List Cell := [", 1)[1].split("]", 1)[0]
    start = (LEFT + 6) // 7
    kinds = []
    candidates = []
    for cell in window.split(","):
        kind, *data = cell.split()
        kinds.append(kind)
        if kind in (".above", ".below"):
            lo, hi, r = map(int, data)
            assert start == lo <= hi
            if kind == ".above":
                assert r > hi
                record(7 * lo, r)
            else:
                assert r < lo
                record(7 * hi, r)
            start = hi + 1
        else:
            assert int(data[0]) == start
            if kind == ".composite":
                d = int(data[1])
                assert len(data) == 2 and 1 < d < start and start % d == 0
            else:
                assert kind == ".candidate" and len(data) == 1
                candidates.append((7 * start, start))
            record(7 * start, start)
            start += 1
    assert start == RIGHT // 7 + 1 and len(kinds) == 738
    assert candidates == hits[13:]
    return sorted(checks.items())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for x, rank in collect(sys.stdin):
        print(x, rank)
