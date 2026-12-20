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


def predecessors(n, D, x):
    """Late-band predecessor states (h, X_prev, D_prev), without a start cap."""
    if n < 1 or min(D, x) <= 0:
        raise ValueError("positive index, denominator and observation required")
    lo, hi = band(1 << (1 << (n-1)))
    for r in range((8*x+8)//9, 8*x//7+1):
        if r == x:
            continue
        disc = x*x+4*r*D
        z = isqrt(disc)
        if z*z != disc:
            continue
        h, rem = divmod(x+z, 2*r)
        if not rem and lo <= h <= hi and 2*x < h:
            assert D == h*(h*r-x)
            yield h, r, D//h


def histories(n, D, x, depth, anchor=None):
    """Newest first. Optional anchor is (D, X) at n-depth."""
    if not 0 <= depth <= n:
        raise ValueError("invalid history depth")
    if depth == 0:
        if anchor is None or anchor == (D, x):
            yield ()
        return
    for h, r, s in predecessors(n, D, x):
        for tail in histories(n-1, s, r, depth-1, anchor):
            yield ((h, r, s),)+tail


def square_ok(u, p, t):
    """Composite and nonunit cases included. Independent of the input band."""
    return any(((p-u)*z*z-(t-p)) % p == 0 for z in range(p//2+1))


def scan(n, depth, back, radius=None):
    """Count initial states, not paths. Optional radius restricts b_n only."""
    if not 3 <= n or not 1 <= back <= n or depth < 0 or (radius is not None and radius < 0):
        raise ValueError("need n >= 3, 1 <= back <= n and nonnegative search bounds")
    counts, branches, failures = Counter(), Counter(), Counter()
    start = 1 << (1 << n)
    lo, hi = band(start)
    if radius is not None:
        lo, hi = max(lo, start-radius), min(hi, start+radius)
    for a in range(1, 2**n+1):
        for d in successors(a):
            if d > 2**n:
                continue
            for x in range(lo, hi+1):
                D = x*a-d
                paths = list(histories(n, D, a, back))
                branches[len(paths)] += 1
                u, p, b, scale = a, d, x, start
                for k in range(depth+1):
                    counts[k, 0] += 1
                    if paths:
                        counts[k, back] += 1
                    if k == depth:
                        break
                    t = p+(-u*b*b) % p
                    if 8*t > 9*p:
                        t -= p
                    if t == p or 8*t < 7*p:
                        failures["observation"] += 1
                        break
                    c = advance(b, u, p, t)
                    scale *= scale
                    if 2*p >= b or not 7*scale <= 8*c <= 9*scale:
                        failures["input"] += 1
                        break
                    b, u, p = c, p, t
    return counts, branches, failures


def anchored_scan(n, depth):
    """Exhaust n=5,6 with the full band history from index 4.

    Propagate an upper bound backwards from X_n, then generate the same
    histories forwards. No X_4 <= 16 assumption is made here.
    """
    if n not in (5, 6) or depth < 0:
        raise ValueError("use n=5 or 6 and nonnegative depth")
    caps = [2**n]
    for _ in range(n-4):
        caps.insert(0, 8*caps[0]//7)
    caps.append(2**n)
    lo, hi = band(65536)
    states, attempts = Counter(), Counter()
    for r in range(1, caps[0]+1):
        for x in successors(r):
            if x > caps[1]:
                continue
            attempts[0] += hi-lo+1
            for h in range(lo, hi+1):
                u, p, b, scale = r, x, h, 65536
                for i in range(n-4):
                    t = (-u*b*b) % p
                    if 8*t < 7*p:
                        t += p
                    if t == p or 8*t > 9*p or t > caps[i+2]:
                        break
                    c = advance(b, u, p, t)
                    scale *= scale
                    if not 7*scale <= 8*c <= 9*scale:
                        break
                    attempts[i+1] += 1
                    u, p, b = p, t, c
                else:
                    states[b, u, p] += 1
    counts = Counter()
    for (b, u, p), paths in states.items():
        scale = 1 << (1 << n)
        assert paths == sum(1 for _ in histories(n, b*u-p, u, n-4))
        counts[0] += 1
        for k in range(1, depth+1):
            # A different implementation from the remainder calculation above.
            c = (2*b*b*u+p)//(2*p)+1-b
            t = (b+c)*p-b*b*u
            scale *= scale
            if (b <= 2*p or t == p or not 7*p <= 8*t <= 9*p or
                    not 7*scale <= 8*c <= 9*scale):
                break
            counts[k] += 1
            b, u, p = c, p, t
    return attempts, Counter(states.values()), counts


if __name__ == '__main__':
    for n in (3, 4, 5, 6):
        depth = 10
        counts, branches, failures = scan(n, depth, 1, None if n <= 4 else 512)
        if n <= 4:
            assert lifted(n, depth) == direct(n, depth) == Counter(
                {k: counts[k, 0] for k in range(depth+1)})
        triples = [(u, p, t) for u in range(1, 2**n+1) for p in successors(u)
                   if p <= 2**n for t in successors(p)]
        print(n, len(triples), sum(square_ok(*s) for s in triples), branches, failures)
        for j in (0, 1):
            print(j, [counts[k, j] for k in range(depth+1)])
        if n >= 5:
            print("from index 4", anchored_scan(n, depth))
