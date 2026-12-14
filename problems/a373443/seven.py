"""Reproduce the 7-adic trees and check the remaining finite prime pairs.

Python 3.10+, standard library only. Here a denotes the exponent of V = 2w,
one larger than the exponent in the Lean statement. See README.md.
"""

from collections import Counter
from pathlib import Path

CUTOFF = [14, 15, 16, 31, 45, 12, 12, 13, 27, 41, 8, 9, 10, 13, 27, 41]
ROOTS = [6, 0, 6, 6, 6, 6, 0, 6, 6, 6, 6, 0, 0, 0, 0, 0]
NAME = "oeis-a373443.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1"


def require(condition):
    if not condition:
        raise ValueError("invalid certificate")


def H(x):
    return x * (2 * x - 1)


def options(V, b, r):
    d = 7**b
    for a in range(2, V.bit_length()):
        w = 2**a
        if w * d < V // 2:
            continue  # Omitting a shift just makes pruning weaker.
        cap = w * d * ((2 * w - 1) * ((7 * d - 1) // 6) + 1)
        for z in range(w * (V * r * pow(w, -1, d) % d), 6 * V, w * d):
            if z:
                yield z, cap, a, b


def chain(V, L, U, moves):
    y = 0
    steps = []
    while y < U - 4 * V:
        best = max((m for m in moves if y < m[0] <= L and
                    (m[0] - y) * (4 * U - 2 * (m[0] + y)) <= m[1]), default=None)
        if not best:
            return []
        y, _, j, i = best
        steps.append((y, j, i))
    return steps


def verify_chain(V, L, U, P, residues, steps):
    y = 0
    for z, j, i in steps:
        w, d = 2**j, 7**i
        require(4 <= w and V % w == z % w == 0 and y < z <= L)
        require(P % d == 0 and (any((z - V * r) % d == 0 for r in residues)
                                 or (d == 7 and z % 7 in (0, 6 * V % 7))))
        sigma = (2 * w - 1) * sum(7**k for k in range(i + 1))
        require(2 * ((U - y)**2 - (U - z)**2) <= w * d * (sigma + 1))
        y = z
    require(U <= y + 4 * V)


def tree(V, L, U, root, depth):
    leaves = []

    def walk(b, r, old):
        if depth == 22 and 7**(b-1) > 2*V:
            raise ValueError("uncovered branch in the infinite range")
        moves = old + list(options(V, b, r))
        steps = chain(V, L, U, moves)
        if steps:
            verify_chain(V, L, U, 7**b, (r,), steps)
            return "(.cut [" + ",".join(f"({z},{j},{i})" for z, j, i in steps) + "])"
        if b == depth:
            leaves.append((r, moves))
            return ".keep"
        return "(.fork " + " ".join(walk(b + 1, r + i * 7**b, moves)
                                     for i in range(7)) + ")"

    result = walk(1, root, list(options(V, 1, 6 - root)))
    return result, leaves


def compare_trees():
    path = Path(__file__).resolve().parents[2] / "reductions" / (NAME + ".lean")
    chunks = {}
    definitions = {}
    for line in path.read_text().splitlines():
        if line.startswith("private def ") and " : RootTree := " in line:
            name, expr = line[12:].split(" : RootTree := ")
            for key in sorted(chunks, key=len, reverse=True):
                expr = expr.replace(key, chunks[key])
            if name.startswith("chunk"):
                chunks[name] = "(" + expr + ")"
            else:
                definitions[name] = expr
    for l, (a, root) in enumerate(zip(CUTOFF, ROOTS, strict=True), 32):
        V = 2**a
        t, leaves = tree(V, l * V // 8, (l + 1) * V // 8, root, 22)
        require(not leaves and definitions[f"t{l}"] == t)


def witness(k, p, q, n, w):
    for d in range(7, 200, 2):
        if (d < p and p % d == 0) or (d < q and q % d == 0):
            return 0, d
    for j in range(1, 80):
        u = 2 * w >> (j.bit_length() - 1)
        t = k + 7 * w - j * u
        if t < 0 or H(t) >= n:
            continue
        r = (n - H(t)) // u
        for f in range(2, min(2 * u, 1200) + 1):
            if r % f == 0 and r // f <= u * f:
                require(n == H(t) + u * f * (r // f))
                return j, f
    # 7 <= sigma(4)+1, 19 <= 28 and 313 <= 28*19.
    require(n == H(2239) + 4 * 7 * 19 * 313)
    return 0, 0


def candidates(a, l, joint=True):
    V = 2**a
    w = V // 2
    L, U = l * V // 8, (l + 1) * V // 8
    b = round(a / 2.80735)  # Depth affects speed only.
    P = 7**b
    _, left = tree(V, L, U, 0, b)
    _, right = tree(V, L, U, 6, b)
    inv = pow(4, -1, P)
    for r, u in left:
        for s, v in right:
            x = L + ((1 + 2 * V * (r + s)) * inv - L) % P
            if x >= U:
                continue
            if joint and (steps := chain(V, L, U, u + v)):
                verify_chain(V, L, U, P, (r, s), steps)
                continue
            for y in range(x, U, P):
                k = y - 7 * w
                if k <= w:
                    continue
                floor = max(128 * w * w, H(k + 2 * w) + 7 * w * (15 * w + 1))
                for t in range(2 * V * r * s % P, (H(y) - floor) // V + 1, P):
                    n = H(y) - V * t
                    if n <= 1332329 or n % 5 < 2 or n % 3 == 0 or n % 9 == 1:
                        continue
                    p, rem = divmod(n - H(k), 7 * w)
                    q, rem2 = divmod(n - H(k + 2 * w), 7 * w)
                    require(rem == rem2 == 0 and p > q > 15 * w)
                    if all(z % d for z in (p, q) for d in (3, 5)):
                        yield k, p, q, n


def compare_small():
    """Rebuild the six-scale Lean block without the joint pruning shortcut."""
    path = Path(__file__).resolve().parents[2] / "proofs" / (NAME + ".H1.lean")
    lines = []
    for a in range(8, 14):
        V = 2**a
        w = V // 2
        b = round(a / 2.80735)
        for l in range(32, 48):
            L, U = l * V // 8, (l + 1) * V // 8
            tr, left = tree(V, L, U, 0, b)
            ts, right = tree(V, L, U, 6, b)
            rs = [r for r, _ in left]
            ss = [s for s, _ in right]
            ws = []
            for k, p, q, n in candidates(a, l, joint=False):
                j, f = witness(k, p, q, n, w)
                if j:
                    u = V >> (j.bit_length() - 1)
                    z = k + 7 * w - j * u
                    ws.append((z, u.bit_length() - 1, f, (n - H(z)) // (u * f)))
                elif f:
                    ws.append((0, 0, f, 0))
            name = f"c{a}_{l}"
            lines.append(f"private def {name} : Cert := ⟨{b-1},{pow(4,-1,7**b)},"
                         f"{rs},{tr},{ss},{ts},{list(dict.fromkeys(ws))}⟩")
            lines.append(f"private theorem ok{a}_{l} : checks {V} {L} {U} {name} := by decide +kernel")
    require("\n".join(lines) in path.read_text())


def check():
    compare_trees()
    compare_small()
    counts = Counter()
    for l, bound in enumerate(CUTOFF, 32):
        for a in range(8, bound):
            for row in candidates(a, l):
                j, d = witness(*row, 2**(a - 1))
                counts["practical" if j or not d else "divisor"] += 1
    print("Matched 16 infinite and 96 finite certificates.", dict(counts))


if __name__ == "__main__":
    check()
