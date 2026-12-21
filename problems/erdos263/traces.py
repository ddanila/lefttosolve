"""Exact finite seed census using the band and ratios in Frontier.lean."""
from collections import Counter
from math import gcd, prod


def steps(b, x, y, scale):
    """Enumerate one continuation, including the boundary of the band."""
    # The next observation lies in an interval of width y/4.
    lo = (7*y + 7)//8
    t = lo + (-b*b*x-lo) % y
    if 8*t > 9*y or t == y or t >= 2*y or 2*y >= b:
        return
    c = (b*b*x+t)//y-b
    if 7*scale**2 <= 8*c <= 9*scale**2:
        yield c, y, t


def census(n, depth):
    scale = 2**(2**n)
    limit = 2**n
    ratios = [(x, y) for x in range(1, limit+1) for y in range(1, limit+1)
              if x != y and 7*x <= 8*y <= 9*x]
    counts = [0]*(depth+1)
    ends = Counter()
    for b in range((7*scale+7)//8, 9*scale//8+1):
        for x, y in ratios:
            cur, size = (b, x, y), scale
            counts[0] += 1
            for k in range(1, depth+1):
                cur = next(steps(*cur, size), None)
                if cur is None:
                    break
                counts[k] += 1
                size *= size
            if cur is not None:
                ends[b] += 1
    return counts, ends


def double_crossing(p):
    """p-2 clean steps with p active. The next rise by three would hit p."""
    heights = [p+3+3*i for i in range(p-1)]
    modulus = prod(heights)
    v = modulus * (p + 3*pow(modulus, -1, p) % p) - 3
    start = v
    inputs = []
    for x in heights[:-1]:
        a, rem = divmod(v+3, x)
        if rem or gcd(x, v) != 1:
            raise ArithmeticError('failed clean step')
        inputs.append(a+1)
        v *= a+1
    return heights, start, inputs


if __name__ == '__main__':
    for n in (3, 4):
        counts, ends = census(n, 8)
        print(n, counts, len(ends))
