"""Obstructions to short words of clean rises, normalized by squarefree part.

Each witness is a prime at which the backwards polynomial has no new collisions
and is rootless. The passage to fresh primes is on paper (Chebotarev).
"""
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt

from mergers import primes


@lru_cache(None)
def roots(p):
    return {i*i % p: i for i in range((p+1)//2)}


@lru_cache(None)
def critical_value(word):
    # Image in Q of the critical point of the first map in this suffix.
    t = -sum(word[1:-1])
    v = Fraction(-t, 2)
    u = t-word[0]
    for d in word[:-1]:
        v = v*(v+u+d)/u
        u += d
    return v+word[-1]


def witnesses_failure(word, p):
    """True if all preimages disappear, without any additional collisions."""
    if word[-1] % p == 0:
        return False
    target = {-word[-1] % p}
    t = 0
    half = (p+1)//2
    table = roots(p)
    for depth, d in enumerate(reversed(word[:-1]), 2):
        u = (t-d) % p
        if not u:
            return False
        # The critical point -t/2 has rational image. If any geometric
        # root of the composition is multiple, this test must fire.
        if (-t*t*pow(4*u, -1, p)) % p in target and critical_value(word[-depth:]):
            return False
        prev = set()
        for w in target:
            r = table.get((t*t+4*u*w) % p)
            if r is not None:
                prev.update((((r-t)*half) % p, ((-r-t)*half) % p))
        target, t = prev, u
    return not target


def primitive(word):
    common = gcd(*word)
    return tuple(d//common for d in word)


@lru_cache(None)
def witness(word):
    return next((p for p in POOL if witnesses_failure(word, p)), None)


POOL = primes(500)


def search(size, depth=8):
    """Overapproximate paths with jumps in 1²,...,size². Stop at a forced repeat."""
    steps = [i*i for i in range(1, size+1)]
    paths = [(a, b) for a in steps for b in steps]
    for _ in range(3, depth+1):
        kept = []
        rejected = 0
        for path in paths:
            for d in steps:
                word = path+(d,)
                if d == path[-1] or all(witness(primitive(word[-k:])) is None
                                      for k in range(3, len(word)+1)):
                    kept.append(word)
                else:
                    rejected += 1
        changes = [w for w in kept if w[-2] != w[-1]]
        yield len(kept[0]), len(kept), rejected, changes
        if not changes:
            return
        paths = kept


if __name__ == '__main__':
    for size in (3, 10, 20, 32, 50):
        for depth, count, rejected, changes in search(size):
            print(size, depth, count, rejected, len(changes), changes[:1], flush=True)
