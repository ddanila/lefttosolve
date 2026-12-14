"""Emit the SevenCodes namespace for the large finite A373443 child.

Depths are heuristic choices indexed by interval and then log2(V) - 14.
They minimize an estimate of kernel work near log base seven of V.
Lean verifies both trees and every surviving pair, independently of this script.
"""

import string
from collections import Counter

from seven import CUTOFF, chain, options

DEPTHS = {
    33: [5],
    34: [5, 5],
    35: [5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10],
    36: [
        5,
        5,
        6,
        6,
        6,
        7,
        7,
        7,
        8,
        8,
        9,
        9,
        9,
        9,
        10,
        10,
        11,
        11,
        11,
        12,
        12,
        12,
        13,
        13,
        13,
        14,
        14,
        15,
        15,
        15,
        15,
    ],
    40: [5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9],
    41: [
        5,
        5,
        6,
        6,
        6,
        7,
        7,
        7,
        8,
        8,
        9,
        9,
        9,
        10,
        10,
        10,
        11,
        11,
        11,
        12,
        12,
        13,
        13,
        13,
        13,
        14,
        14,
    ],
    46: [5, 5, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9],
    47: [
        5,
        6,
        6,
        6,
        7,
        7,
        7,
        8,
        8,
        8,
        9,
        9,
        9,
        10,
        10,
        10,
        11,
        11,
        11,
        12,
        12,
        12,
        13,
        13,
        14,
        14,
        14,
    ],
}


def make(a, l, b, root):
    V = 2**a
    L = l * V // 8
    U = L + V // 8

    def walk(i, r, old):
        moves = old + list(options(V, i, r))
        steps = chain(V, L, U, moves)
        if steps:
            out = []
            for z, j, h in steps:
                w = 2**j
                d = 7**h
                rem = z % d
                sel = 0 if rem == V * r % d else 1 if rem == 0 else 2
                assert sel == 0 or h == 1
                out.append((a - j, h, sel, z // (d * w)))
            return ("cut", tuple(out))
        if i == b:
            return ("keep",)
        return ("fork", tuple(walk(i + 1, r + k * 7**i, moves) for k in range(7)))

    return walk(1, root, list(options(V, 1, 6 - root)))


def visit(t):
    nodes[t] += 1
    if t[0] == "fork":
        for c in t[1]:
            visit(c)


nodes = Counter()
trees = {}
for a in range(14, 45):
    for l in range(32, 48):
        if a >= CUTOFF[l - 32]:
            continue
        b = DEPTHS[l][a - 14]
        trees[a, l] = [make(a, l, b, r) for r in (0, 6)]
        for t in trees[a, l]:
            visit(t)

# Estimated work for bands requiring multiple kernel decisions.
WORK = {
    (18, 47): 4441,
    (21, 46): 5245,
    (24, 35): 6357,
    (24, 47): 6267,
    (27, 47): 4015,
    (28, 47): 4830,
    (29, 47): 8864,
    (30, 47): 11152,
    (31, 47): 10318,
    (32, 41): 6861,
    (32, 47): 18485,
    (33, 41): 4199,
    (33, 47): 11431,
    (34, 41): 5372,
    (34, 47): 44452,
    (35, 41): 28777,
    (35, 47): 208686,
    (36, 47): 25591,
    (37, 47): 39783,
    (38, 36): 4165,
    (38, 41): 8887,
    (38, 47): 30345,
    (40, 36): 8125,
    (40, 41): 7676,
    (40, 47): 27968,
    (41, 36): 17104,
}
refs = Counter()
seen = set()


def count(t):
    if t[0] != "fork" or nodes[t] >= 3:
        refs[t] += 1
        if t in seen:
            return
        seen.add(t)
    if t[0] == "fork":
        for c in t[1]:
            count(c)


for ts in trees.values():
    for t in ts:
        count(t)
letters = string.ascii_uppercase.replace("F", "").replace("C", "").replace("K", "")
names = (
    a + b
    for b in [""]
    + list(string.ascii_lowercase + string.ascii_uppercase)
    + [str(i) for i in range(10, 300)]
    for a in letters
    if a + b
    not in (
        "Or",
        "Eq",
        "Ne",
        "LT",
        "LE",
        "GE",
        "GT",
        "IO",
        "Id",
        "Of",
        "To",
        "In",
        "Re",
        "Is",
        "Pi",
    )
)
alias = {t: next(names) for t, _ in refs.most_common()}
alias = {t: ("GLtree" if name == "GL" else name) for t, name in alias.items()}
print(
    "namespace SevenCodes\nprivate def F := RootTree.fork\nprivate def C := RootTree.cut\nprivate def K := RootTree.keep"
)
seen = set()


def emit(t):
    if t in seen:
        return alias[t]
    if t[0] == "keep":
        expr = "K"
    if t[0] == "cut":
        expr = "C [" + ",".join(f"({a},{b},{c},{e})" for a, b, c, e in t[1]) + "]"
    if t[0] == "fork":
        expr = "F " + " ".join(emit(c) for c in t[1])
    if t in alias:
        seen.add(t)
        print("private def " + alias[t] + " := " + expr)
        return alias[t]
    return "(" + expr + ")"


for (a, l), ts in trees.items():
    b = DEPTHS[l][a - 14]
    V = 2**a
    L = l * V // 8
    U = L + V // 8
    tr, ts = map(emit, ts)
    tag = f"{a}_{l}"
    print(f"private def cert{tag} : Cert := ⟨{b - 1},{pow(4, -1, 7**b)},{tr},{ts}⟩")

    def tips(t):
        return sum(map(tips, t[1])) if t[0] == "fork" else int(t[0] == "keep")

    n = tips(trees[a, l][0])
    step = max(1, n * 4000 // WORK.get((a, l), 1))
    if step >= n or not n:
        print(
            f"private theorem ok{tag} : checks {V} {L} {U} cert{tag} := by decide +kernel"
        )
        continue
    acc = ""
    for i in range(0, n, step):
        name = f"b{tag}_{i}"
        print(
            f"private theorem {name} : batch {V} {L} {U} cert{tag} {i} {step} := by decide +kernel"
        )
        acc = f"(joinBatch {acc} {name})" if acc else name
    print(
        f"private theorem ok{tag} : checks {V} {L} {U} cert{tag} := finishBatch {acc} (by decide +kernel) (by decide +kernel)"
    )
print("end SevenCodes")
