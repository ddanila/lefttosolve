"""Check the greedy pawn paths against the proposed infinite family."""
import argparse
from math import isqrt
from pathlib import Path


def label(x, y):
    diagonal = x + y
    return diagonal * (diagonal + 1) // 2 + y + 1


def square(n):
    diagonal = (isqrt(8 * (n - 1) + 1) - 1) // 2
    y = n - 1 - diagonal * (diagonal + 1) // 2
    return diagonal - y, y


def path(start, limit):
    current = start
    visited = {start}
    yield current
    for _ in range(limit - 1):
        x, y = current
        parity = label(x, y) % 2
        step = 1 + parity
        choices = ((x, y - step), (x - step, y), (x + step, y), (x, y + step))
        for candidate in choices:
            if min(candidate) >= 0 and candidate not in visited and label(*candidate) % 2 != parity:
                current = candidate
                visited.add(current)
                yield current
                break
        else:
            return


def predicted_starts(limit):
    starts = {}
    for k in range(limit):
        row = [(k + 1, 5 * k + offset) for offset in (0, 2, 3, 5)]
        if label(*row[0]) > limit:
            break
        for point in row:
            if label(*point) <= limit:
                starts[label(*point)] = point
    return starts


def verify(bfile, limit, cap):
    known = {}
    for line in bfile.read_text().splitlines():
        line = line.split("#", 1)[0].strip()
        if line:
            n, length = map(int, line.split())
            known[n] = length
    infinite = predicted_starts(limit)
    maximum = (0, 0)
    for n in range(1, limit + 1):
        trace = list(path(square(n), cap))
        if n in infinite:
            if len(trace) < cap or next((point for point in trace if point[1] == 0), None) != (1, 0):
                raise ValueError(f"predicted infinite walk failed at {n}")
            length = 0
        else:
            if len(trace) == cap:
                raise ValueError(f"walk from {n} has not terminated at the cap")
            length = len(trace)
        if n in known and length != known[n]:
            raise ValueError(f"length mismatch at {n}: {length} versus {known[n]}")
        maximum = max(maximum, (length, n))
    return len(infinite), maximum


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bfile", type=Path)
    parser.add_argument("--limit", type=int, default=50000)
    parser.add_argument("--cap", type=int, default=1400)
    args = parser.parse_args()
    infinite, (length, start) = verify(args.bfile, args.limit, args.cap)
    print(f"{infinite} predicted infinite starts; longest stopped walk {length} at {start}")
