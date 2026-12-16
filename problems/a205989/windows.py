"""Verify the finite A205989 quadratic window certificate with exact integers.

The JSON entries are [q mod 3, lower, upper, [[t,b,y], ...]].
Only the list of windows comes from the search. Reconstruct every clause here.
"""
import json
from collections import Counter
from functools import cache
from pathlib import Path


@cache
def label(n):
    """XOR of prime labels, bit zero is the constant 1 (labels of 2 and 5)."""
    if n < 1:
        raise ValueError(n)
    bits = 0
    p = 2
    while n > 1:
        if n % p:
            p += 1
        else:
            bits ^= 1 if p in (2, 5) else 1 << p
            n //= p
    return bits


def clause(residue, lower, upper, t, b, y):
    if not (t > 0 and 3000 % t == 0 and 0 <= y < t and b >= 0
            and b + y > 0 and (b + 1) * t <= 1000):
        raise ValueError((t, b, y))
    # N mod t is fixed for n >= 3 since t divides 3000 and 10^n = 1000 mod 3000.
    # Solve z*q = -y mod t, but only z mod 3 matters in z*N mod t.
    shift = (-y * residue * 1000) % t
    offset = t * b - shift
    if offset < 0:
        raise ValueError("window starts before the reference fraction")
    first = lower * offset // 100 + 1
    last = (upper * (offset + t) - 1) // 100
    return frozenset(label(s) ^ label(t) for s in range(first, last + 1) if s % t == y)


def refute(rows):
    """Prove that no labelling makes some XOR equal to one in every row."""
    active = []
    for row in rows:
        if 1 in row:
            continue
        row = row - {0}
        if not row:
            return 1
        active.append(row)
    if not active:
        raise ValueError("consistent assignment")
    # A singleton forces its XOR to equal 1. Otherwise split on a common XOR.
    smallest = min(active, key=len)
    expr = (next(iter(smallest)) if len(smallest) == 1 else
            Counter(e for row in active for e in row).most_common(1)[0][0])
    pivot = 1 << (expr.bit_length() - 1)
    nodes = 1
    for value in ([1] if len(smallest) == 1 else [0, 1]):
        # Adding expr XOR value to each expression containing pivot eliminates it.
        nodes += refute([frozenset(e ^ expr ^ value if e & pivot else e for e in row)
                         for row in active])
    return nodes


def verify():
    cases = json.loads(Path(__file__).with_name("windows.json").read_text())
    frontier = {1: 300, 2: 300}
    nodes = total = 0
    for residue, lower, upper, windows in cases:
        if not (frontier[residue] == lower < upper <= 400):
            raise ValueError("interval gap or out of range")
        nodes += refute([clause(residue, lower, upper, *row) for row in windows])
        total += len(windows)
        frontier[residue] = upper
    print(len(cases), "intervals,", total, "windows,", nodes, "nodes,", frontier)
    if min(frontier.values()) < 396:
        raise ValueError("incomplete coverage")


if __name__ == "__main__":
    verify()
