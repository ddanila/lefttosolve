"""Count Frontier windows by progressions of starting inputs, with exact endpoints."""
from math import gcd, isqrt


def band(scale, d):
    lo, hi = (7*scale+7)//8, 9*scale//8
    if d is not None:
        lo = max(lo, (d+1)*scale//(d+2)+1)
        if d:
            hi = min(hi, ((d+1)*scale-1)//d)
    return lo, hi


def pullback(word, lower):
    """Least starting integer reaching lower on the increasing quadratic branch."""
    for j in reversed(range(len(word)-2)):
        x, y, t = word[j:j+3]
        disc = y*y + 4*x*(y*lower-t)
        lower = (y + isqrt(disc-1) + 2*x)//(2*x)
    return lower


def count(n, depth, d=None, delay=0, *, observe=None):
    if n < 3 or depth < 0 or delay < 0 or (d is not None and d < 0):
        raise ValueError('require n >= 3 and nonnegative depth, d and delay')
    counts = [0]*(depth+1)
    limit = 1 << n
    scale = 1 << limit
    lo, hi = band(scale, d if delay == 0 else None)

    def visit(word, first, last, step, weight, size):
        if first > last:
            return
        k = len(word)-2
        length = (last-first)//step+1
        counts[k] += weight*length
        if observe is not None:
            observe(word, first, last, step, weight)
        if k == depth:
            return
        x, y = word[-2:]
        period = y//gcd(x, y)
        stride = period*step
        size *= size
        low, high = band(size, d if k+1 >= delay else None)
        for offset in range(min(period, length)):
            start = first+step*offset
            b = start
            for u, v, w in zip(word, word[1:], word[2:]):
                b = (u*b*b+w)//v-b
            bottom = (7*y+7)//8
            t = bottom + (-x*b*b-bottom) % y
            if t == y or 8*t > 9*y:
                continue
            child = word+(t,)
            left = max(start, pullback(child, low))
            right = min(last, pullback(child, high+1)-1)
            visit(child, left+(start-left) % stride, right, stride, weight, size)

    # Common scaling persists by the recurrence. For n >= 3 the scale
    # already dominates twice every permitted observation, and then squares.
    for x in range(1, limit+1):
        for y in range((7*x+7)//8, min(limit, 9*x//8)+1):
            if x != y and gcd(x, y) == 1:
                visit((x, y), lo, hi, 1, limit//max(x, y), scale)
    return counts


def avoidance(end):
    """Yield (scale, prefix, input, denominator, remainder) starting at 14."""
    prefix = 1
    for i in range(14, end+1):
        scale = 1 << (1 << i)
        base = 2 if i % 2 == 0 else 3
        c = base
        while c <= i:
            c *= base
        a = 6*(((scale-7)*c-prefix)//(6*prefix))+1
        b = 6*(a*prefix//(6*c)+1)+1
        yield scale, prefix, b, c, b*c-a*prefix
        prefix *= b
