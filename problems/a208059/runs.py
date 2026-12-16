"""Replay signed-trail steps and check the sign-run identities."""
from collections import deque
from itertools import accumulate


def digits(x):
    return [int(c) for c in str(abs(x))]


def replay(start, limit):
    x = start
    queue = deque()
    previous = None
    expected_up = 0
    written = 0
    peak = x
    mass = 0
    run = 0
    ascent = []
    down = False
    count_down = 0
    for step in range(1, limit + 1):
        sign = 1 if x > 0 else -1
        word = digits(x)
        queue.extend(sign*d for d in word)
        written += len(word)
        mass += sum(word)
        run += 1
        head = queue.popleft()
        if not down:
            ascent.extend(word)
        if head*sign > 0:
            down = True
        if down:
            count_down += 1
        y = x-head
        if x*y <= 0:
            assert run-count_down == expected_up
            expected_up = written-count_down
            written = 0
            if previous is not None:
                assert previous == peak
            if sum(ascent) >= peak:
                crossing = next((i, s) for i, s in enumerate(accumulate(ascent), 1)
                                if s >= peak)
                assert crossing == (count_down, peak+abs(y))
            yield step, run, peak, count_down, abs(y), sum(ascent) >= peak
            if y == 0:
                return
            previous = mass-peak
            mass, run, count_down = 0, 0, 0
            down = False
            ascent = []
            peak = abs(y)
        peak = max(peak, abs(y))
        x = y


if __name__ == '__main__':
    for n in range(1, 101):
        rows = list(replay(n, 20000))
        if n == 40:
            print(*rows, sep='\n')
