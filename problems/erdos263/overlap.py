"""Audit surviving changes, discriminant relations and periodic residue paths."""
from collections import Counter
from itertools import combinations
from math import isqrt, prod
import sys

from mergers import primes
from words import primitive, witnesses_failure


def ancestors(word):
    """Integer paths and the first nonsquare discriminant on each dead branch."""
    nodes = {-word[-1]}
    height = 0
    dead = set()
    for d in reversed(word[:-1]):
        nxt = set()
        for x in nodes:
            delta = height**2 - 4*(height+d)*x
            if delta >= 0 and (t := isqrt(delta))**2 == delta:
                nxt.update(((height+t)//2, (height-t)//2))
            else:
                dead.add(delta)
        nodes = nxt
        height += d
    return nodes, tuple(sorted(dead))


def odd_relation(dead):
    """An odd subset multiplying to a square obstructs simultaneous nonsquares."""
    for k in range(1, len(dead)+1, 2):
        for subset in combinations(dead, k):
            value = prod(subset)
            if value > 0 and isqrt(value)**2 == value:
                return subset
    return None


def survivors(stream):
    counts = Counter()
    seen = set()
    for row in stream:
        word = primitive(tuple(map(int, row.split())))
        if word in seen:
            continue
        seen.add(word)
        roots, dead = ancestors(word)
        if roots:
            counts[len(word), "integral"] += 1
            continue
        relation = odd_relation(dead)
        counts[len(word), "dependent" if relation else "independent"] += 1
        witness = next((p for p in primes(5000) if p > 500 and witnesses_failure(word, p)), None)
        print(word, dead, relation, witness)
    print(sorted(counts.items()))


def advance(p, state, rise):
    """Every clean transition in F_p, including the singular height and b=0."""
    u, v = state
    t = (u+rise) % p
    if u:
        return {(t, v*(v+t)*pow(u, -1, p) % p)} - {(0, 0)}
    if (v+t) % p:
        return set()
    return {(t, b*v % p) for b in range(p) if t or b*v % p}


def periodic(p, word):
    """Greatest set of phase-zero states surviving arbitrarily many cycles."""
    states = {(u, v) for u in range(p) for v in range(p) if u or v}
    while states:
        old = states
        for d in word:
            states = {z for s in states for z in advance(p, s, d)}
        if states == old:
            break
    return states


if __name__ == "__main__":
    survivors(sys.stdin)
    for word in [(1,), (1, 4), (1, 9), (1, 4, 9), (1, 1, 4), (1, 4, 4),
                 (1, 1, 1, 1, 53361, 4), (16384, 16384, 16384, 1089)]:
        print(word, [p for p in [2, 3]+primes(43) if not periodic(p, word)])
