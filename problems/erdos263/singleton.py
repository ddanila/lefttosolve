"""Exact terminal Hankel tests. Never prune an intermediate zero."""
from math import gcd
from decisive import band, count
from retained import hybrid


def determinant(word):
    x, y, z, w, t = word
    return x*(z*t-w*w)-y*(y*t-z*w)+z*(y*w-z*z)


def replay(n, b, x, y, depth):
    """Given an admissible initial triple, return heights and first failed edge."""
    path = (x, y)
    for i in range(n, n+depth):
        e = ((b % y)**2*(y-x)+y//2) % y - y//2
        if not e or 8*abs(e) > y:
            return path, e, 'height'
        z = y+e
        d = gcd(x, y)
        assert gcd(y, z) == d*gcd((b % y)**2, y//d)
        c, rem = divmod(b*b*x+z, y)
        assert not rem
        c -= b
        lo, hi = band(1 << (1 << (i+1)), None)
        if c < lo or c > hi:
            return path, e, 'low' if c < lo else 'high'
        path += (z,)
        b, x, y = c, y, z
    return path, None, 'limit'


def census(n, split, depth):
    if split < 3:
        raise ValueError('need at least three edges')
    nonzero = [0]*(depth+1)
    recover = [0]*(depth+1)

    def visit(word, k, weight):
        if determinant(word[k-3:k+2]):
            nonzero[k] += weight
            if k > 3 and not determinant(word[k-4:k+1]):
                recover[k] += weight

    def prefix(word, first, last, step, weight):
        k = len(word)-2
        if k >= 3:
            visit(word, k, weight*((last-first)//step+1))

    def suffix(start, word, weight, reason):
        for k in range(split+1, len(word)-1):
            visit(word, k, weight)

    levels = count(n, split, observe=prefix)
    all_hits, _, best = hybrid(n, split, depth, observe=suffix)
    assert levels == all_hits[:split+1]
    return all_hits, nonzero, recover, best[max(best)]


if __name__ == '__main__':
    for n, split, depth in [(4, 3, 8), (5, 5, 17)]:
        total, rank, recover, (b, word) = census(n, split, depth)
        print(n, total[3:], rank[3:], recover[3:], flush=True)
        print(b, replay(n, b, *word[:2], depth), flush=True)
