"""Look for a fifth row on the rational extension of the 4 by 4 example."""

from math import gcd

from anchors import square
from rational import divisors

rows = {0, 8880399360, 2994947865, 59803394560}
cols = [t*t for t in (1512, 19656, 78468, 110292, 286104)]


def extensions(limit):
    gap = (cols[1]-cols[0])//4
    factors = [(f, gap//f) for f in divisors(gap)]
    # The two half-difference factors split the denominator into coprime
    # parts. Swap the factors to keep a <= b. Their order need not match
    # the order of the parts, so use every oriented factor pair of gap.
    for a in range(1, limit+1):
        if a*a > limit:
            break
        for b in range(a, limit//a+1):
            if gcd(a, b) != 1:
                continue
            d = a*b
            aa, bb, dd = a*a, b*b, d*d
            delta = (cols[2]-cols[0])*dd
            for f, g in factors:
                u = abs(f*aa-g*bb)
                if gcd(u, d) != 1 or not square(u*u+delta):
                    continue
                x = u*u-cols[0]*dd
                if all(square(x+y*dd) for y in cols):
                    yield x, d


if __name__ == '__main__':
    assert all(square(x+y) for x in rows for y in cols)
    found = set(extensions(10000))
    print(sorted(found))
    assert found == {(x, 1) for x in rows}
