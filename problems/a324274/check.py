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


def top_continuation(a, previous):
    """Predict the walk from the first top-row turning square."""
    k = (a - 2) // 4
    top_history = tuple(x for x, y in previous if y == 0)
    trace = [(x, 0) for j in range(k, -1, -1)
             for x in (4 * j + 2, 4 * j + 3, 4 * j + 1, 4 * j)]
    trace.append((0, 2))
    if top_history == (a + 5, a + 3, a + 2) and (a + 5, 1) in previous:
        trace.extend((x, 1) for j in range(k + 1)
                     for x in (4 * j, 4 * j + 2, 4 * j + 1, 4 * j + 3))
        trace.extend(((a + 2, 1), (a + 4, 1), (a + 3, 1), (a + 3, 3),
                      (a + 3, 2), (a + 1, 2), (a, 2)))
        for j in range(k, 0, -1):
            trace.extend((x, 2) for x in (4 * j, 4 * j + 1, 4 * j - 1, 4 * j - 2))
        if k == 0:
            trace.append((4, 2))
        else:
            trace.extend(((2, 4), (2, 3), (0, 3), (0, 4), (0, 6), (0, 5),
                          (2, 5), (1, 5), (1, 3), (1, 2), (1, 4)))
        return trace

    last_block = k + 2 if top_history == (a + 5, a + 3, a + 2) else k + 1
    trace.extend((x, 1) for j in range(last_block + 1)
                 for x in (4 * j, 4 * j + 2, 4 * j + 1, 4 * j + 3))
    match top_history:
        case ():
            tail = (a + 5, a + 3, a + 2, a + 4)
        case (_,):
            tail = (a + 5, a + 3)
        case (_, _):
            tail = (a + 5, a + 7, a + 6, a + 4)
        case (_, _, _):
            tail = (a + 9, a + 7, a + 6, a + 4)
        case _:
            raise ValueError(f"unexpected top-row history {top_history}")
    trace.extend((x, 0) for x in tail)
    return trace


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
            for i, (current, following) in enumerate(zip(trace, trace[1:])):
                if label(*current) < label(*following):
                    a, y = current
                    if y == 0 and a % 4 == 2 and trace[i:] != top_continuation(a, trace[:i]):
                        raise ValueError(f"top-row continuation mismatch at {n}")
                    break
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
