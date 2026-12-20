"""Exact finite windows from Frontier263. No floating point or heuristic pruning."""
from collections import Counter
from math import gcd, isqrt


def band(scale):
    return (7*scale+7)//8, 9*scale//8


def successors(u):
    return (p for p in range((7*u+7)//8, 9*u//8+1) if p != u)


def edges(word):
    return zip(word, word[1:], word[2:])


def advance(x, u, p, t):
    y, r = divmod(x*x*u+t, p)
    return None if r else y-x


def inverse(n, word):
    """Integer interval before residue constraints, using positive quadratic roots."""
    steps = len(word)-2
    lo, hi = band(1 << (1 << (n+steps)))
    for i in reversed(range(steps)):
        u, p, t = word[i:i+3]
        left, right = band(1 << (1 << (n+i)))
        # Require p*lo <= u*x*x-p*x+t <= p*hi, with x>2p.
        a = p*p+4*u*(p*lo-t)
        z = p*p+4*u*(p*hi-t)
        lo = max(left, 2*p+1, (p+isqrt(a-1))//(2*u)+1)
        hi = min(right, (p+isqrt(z))//(2*u))
        if hi < lo:
            return None
    return lo, hi


def evaluate(x, word):
    for u, p, t in edges(word):
        x = advance(x, u, p, t)
        if x is None:
            return None
    return x


def classes(word, limit=None):
    """Lift only surviving classes. Optionally stop once each has at most one start."""
    residues, mod = [0], 1
    for i, (u, p, _) in enumerate(edges(word)):
        if not residues or (limit is not None and mod >= limit):
            break
        factor = p//gcd(u, p)
        residues = [r for s in residues for r in range(s, factor*mod, mod)
                    if evaluate(r, word[:i+3]) is not None]
        mod *= factor
    return residues, mod


def candidates(n, word):
    interval = inverse(n, word)
    if interval is None:
        return
    lo, hi = interval
    residues, mod = classes(word, hi-lo+1)
    for r in residues:
        for x in range(lo+(r-lo) % mod, hi+1, mod):
            if evaluate(x, word) is not None:
                yield x


def lifted(n, depth):
    """All windows by observation words. Empty prefixes are pruned exactly."""
    counts = Counter()

    def extend(word):
        k = len(word)-2
        count = sum(1 for _ in candidates(n, word))
        if count:
            counts[k] += count
            if k < depth:
                for t in successors(word[-1]):
                    extend(word+(t,))

    for u in range(1, 2**n+1):
        for p in successors(u):
            if p <= 2**n:
                extend((u, p))
    return counts


def direct(n, depth):
    """Independent enumeration by the initial integer and the two observations."""
    counts = Counter()
    start = 1 << (1 << n)
    lo, hi = band(start)
    for a in range(1, 2**n+1):
        for d in successors(a):
            if d > 2**n:
                continue
            for x in range(lo, hi+1):
                u, p, b, scale = a, d, x, start
                counts[0] += 1
                for i in range(1, depth+1):
                    if 2*p >= b:
                        break
                    c = (2*b*b*u+p)//(2*p)+1-b
                    t = (b+c)*p-b*b*u
                    scale *= scale
                    if t == p or not 7*p <= 8*t <= 9*p or not 7*scale <= 8*c <= 9*scale:
                        break
                    counts[i] += 1
                    b, u, p = c, p, t
    return counts


if __name__ == '__main__':
    for n in (3, 4):
        count = lifted(n, 10)
        assert count == direct(n, 10)
        print(n, [count[k] for k in range(11)])
