"""Exact geometric-mean diagnostics. The finite prefix tests never use floats."""
from math import isqrt
from collections import Counter

from decisive import count


def root_floor(value, depth):
    for _ in range(depth):
        value = isqrt(value)
    return value


def word_product(word):
    """Use only with short words. The result has exponentially many bits."""
    value = 1
    for x in word:
        value = value*value*x
    return value


def admissible(n, word):
    """Inclusive bounds on the initial b from all possible ratio-band tails."""
    size = 1 << (1 << n)
    x, y = word[:2]
    depth = len(word)-1
    degree = 1 << depth
    # The unseen mean G_depth/X_depth lies in [7/8,9/8]. Scale
    # by 24A to compare the radical to integer interval endpoints.
    unit = 24*size
    base = (unit*2*size)**degree * word_product(word[:-1]) * word[-1]
    lo = root_floor(7*base//8, depth)
    hi = root_floor(9*base//8, depth)
    lo += 8*lo**degree < 7*base
    # [lo,hi] rounds inward because the comparison endpoints are integers.
    stride = 2*x*unit
    return ((lo+y*unit-72*x+stride-1)//stride, (hi+y*unit-x)//stride)


def survey(n, depth):
    """Filter progression endpoints, without enumerating the individual seeds."""
    left = [0]*(depth+1)
    examples = [None]*(depth+1)

    def visit(word, first, last, step, weight):
        k = len(word)-2
        lo, hi = admissible(n, word)
        start = max(lo, first)
        start += (first-start) % step
        end = min(last, hi)
        if start <= end:
            left[k] += weight*((end-start)//step+1)
            if examples[k] is None:
                examples[k] = (start, word)

    return count(n, depth, observe=visit), left, examples


def factors(x):
    if x < 1:
        raise ValueError('positive observations required')
    f = Counter()
    p = 2
    while p*p <= x:
        while x % p == 0:
            f[p] += 1
            x //= p
        p += 1
    if x != 1:
        f[x] += 1
    return f


def integral_cut(n, word):
    """Exact power test by prime valuations, including the terminal factor 1/2."""
    if not word:
        raise ValueError('empty word')
    v = Counter()
    for x in word[:-1]:
        v.update(v.copy())
        v.update(factors(x))
    v.update(factors(word[-1]))
    degree = 1 << (len(word)-1)
    v[2] += ((1 << n)+1)*degree-1
    return all(e >= 0 and e % degree == 0 for e in v.values())


def interval(n, word, bits=160):
    """Outward dyadic enclosure for cut, keeping the scale normalized."""
    unit = 1 << bits
    lo = hi = word[-1]*unit//2
    for x in reversed(word[:-1]):
        lo = isqrt(lo*x*unit)
        hi = isqrt(hi*x*unit-1)+1
    scale = 2 << (1 << n)
    return scale*lo, scale*hi, unit


if __name__ == '__main__':
    for n, depth in [(3, 1), (4, 8), (5, 5)]:
        before, after, samples = survey(n, depth)
        print(n, before, after, next((s for s in reversed(samples) if s), None))
