"""Find and independently replay forced seed mergers for MSE 5038841."""
from collections import Counter


def chain(u, v, forced):
    # Current value u*t+v, t arbitrary nonnegative.
    steps = ''
    while True:
        yield (u, v), steps
        if u % 2:
            return
        if v % 2 == 0:
            u, v = u // 2, v // 2
            steps += 'H'
        else:
            if forced and (u % 5 or v % 5 == 0):
                return
            u, v = 3*u // 2, (3*v+1) // 2
            steps += 'TH'


def match(a, h):
    good = {}
    for j in range(1, 10):
        if j*a % 5 in (0, 2, 3):
            for pair, steps in chain(j*h, j*a-1, True):
                good[pair] = j, steps
    for (u, v), before in chain(10*h, 10*a-1, False):
        if u % 10 == 0 and v % 10 == 5:
            for pair, after in chain(u // 5, v // 5, False):
                if pair in good:
                    j, seed = good[pair]
                    return j, seed, before + 'D' + after
    return None


def replay(x, y, steps, forced):
    # Values at t=0,1 determine the affine function. Check raw moves.
    for move in steps:
        assert x % 2 == y % 2
        if move == 'H':
            assert x % 2 == 0
            x, y = x // 2, y // 2
        elif move == 'T':
            assert x % 2 == 1
            if forced:
                assert x % 5 == y % 5 != 0
            x, y = 3*x+1, 3*y+1
        else:
            assert move == 'D' and not forced
            assert x % 2 == 1 and x % 5 == y % 5 == 0
            x, y = x // 5, y // 5
    return x, y


def check(d):
    h = 5 * 2**d
    counts = Counter()
    for a in range(1, h, 2):
        result = match(a, h)
        if result is None:
            continue
        j, seed, target = result
        assert 1 <= j < 10 and (j*a) % 5 not in (1, 4)
        assert replay(j*a-1, j*(a+h)-1, seed, True) == replay(
            10*a-1, 10*(a+h)-1, target, False)
        counts[j] += 1
    print(d, sum(counts.values()), 'of', h//2, dict(counts))
    return sum(counts.values())


if __name__ == '__main__':
    for depth, expected in [(4, 0), (8, 138), (12, 2745), (16, 47883)]:
        actual = check(depth)
        assert actual == expected
