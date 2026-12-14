"""Generate and independently check the arithmetic for the prime-quotient leaf.

Run with Python 3.10+ and no dependencies. See README.md for the bridge
from the finite checks to arbitrary integers. No primality oracle is used.
"""

import argparse
from collections import Counter
from pathlib import Path


def require(condition):
    if not condition:
        raise ValueError("invalid certificate")


def hexagonal(k):
    return k * (2 * k - 1)


def depth(a):
    # This affects cost only. Any positive depth works if all checks pass.
    return (3, 4, 4, 5, 5, 5, 6)[(a - 7) % 7] + 3 * ((a - 7) // 7)


def find_chain(v, lower, upper, level, r):
    options = []
    for i in range(1, level + 1):
        p = 5**i
        for a in range(v.bit_length() - 1, 1, -1):
            w = 2**a
            if w * p < 2 * v:
                break
            cap = p * w * ((2 * w - 1) * ((5 * p - 1) // 4) + 1)
            for root in ([r, 3] if i == 1 else [r]):
                for z in range(v * root % (p * w), lower + 1, p * w):
                    options.append((z, cap, a, i))
    y = 0
    steps = []
    while y < 3 * v:
        best = max((o for o in options if o[0] > y and
                    (o[0] - y) * (4 * upper - 2 * (o[0] + y)) <= o[1]),
                   default=None)
        if not best:
            return []
        y, _, a, i = best
        steps.append((y, a, i))
    return steps


def check_chain(v, lower, upper, modulus, r, steps):
    y = 0
    for z, a, i in steps:
        require(a >= 2 and i >= 1)
        w, p = 2**a, 5**i
        require(y < z <= lower <= upper and v % w == z % w == 0)
        require(modulus % p == 0)
        require((z - v * r) % p == 0 or (p == 5 and (z - 3 * v) % 5 == 0))
        sigma = (2 * w - 1) * sum(5**j for j in range(i + 1))
        require(2 * ((upper - y)**2 - (upper - z)**2) <= w * p * (sigma + 1))
        y = z
    require(y >= 3 * v)


def tree(v, lower, upper, root, limit, stats):
    remaining = []

    def visit(r, level):
        p = 5**level
        steps = find_chain(v, lower, upper, level, r)
        if steps:
            check_chain(v, lower, upper, p, r, steps)
            stats["chains"] += 1
            terms = ",".join(f"({z},{a},{i})" for z, a, i in steps)
            return f"(.cut [{terms}])"
        if level == limit:
            remaining.append(r)
            return ".keep"
        children = (visit(r + digit * p, level + 1) for digit in range(5))
        return "(.fork " + " ".join(children) + ")"

    result = visit(root, 1)
    return remaining, result


def factors(t):
    d = 2
    while d * d <= t:
        if t % d == 0:
            yield d
            t //= d
        else:
            d += 1
    if t > 1:
        yield t


def witness(v, x, q, n, stats):
    divisor = next(factors(q))
    if 1 < divisor < q and q % divisor == 0:
        stats["composite"] += 1
        return (0, 0, divisor, 0)
    for j in range(1, 100):
        w = v >> (j.bit_length() - 1)
        k = x - j * w
        residual = n - hexagonal(k)
        if k < 0 or residual <= 0 or residual % w:
            continue
        t = residual // w
        divisors = [1]
        for f in factors(t):
            divisors += [z * f for z in divisors]
        for d in divisors:
            e = t // d
            if 0 < d <= 2 * w and 0 < e <= w * d:
                require(w > 0 and w & (w - 1) == 0)
                require(n == hexagonal(k) + w * d * e)
                stats["practical"] += 1
                return (k, w.bit_length() - 1, d, e)
    raise ValueError(f"unresolved {v=} {x=} {q=} {n=}")


def progression(lo, hi, residue, step):
    return range(lo + (residue - lo) % step, hi, step)


def generate(stats):
    # x/v in (6, 7.5), uniformly from v = 128 onwards.
    check_chain(128, 768, 960, 5, 3, [(64, 6, 1), (384, 7, 1)])
    for a in range(7, 42):
        v = 2**a
        for band in (30, 31):
            lower, upper = band * v // 4, (band + 1) * v // 4
            b = depth(a)
            p = 5**b
            ss, ts = tree(v, lower, upper, 3, b, stats)
            if a == 41:
                require(not ss)
            rs, tr = tree(v, lower, upper, 0, b, stats) if ss else ([], ".keep")
            ws = []
            for r in rs:
                for s in ss:
                    x0 = (1 + 2 * v * (r + s)) * pow(4, -1, p)
                    numerator = 2 * v * (3 - r) * (s - 3)
                    require(numerator % 5 == 0)
                    for x in progression(lower, upper, x0, p):
                        for q in progression(11 * v + 1, 16 * v + 1, numerator // 5, p // 5):
                            n = hexagonal(x - 3 * v) + 5 * v * q
                            if n <= hexagonal(x) and (hexagonal(x) - n) % (40 * v) == 0:
                                ws.append(witness(v, x, q, n, stats))
            big = "true" if a == 41 else "false"
            name = f"{a}_{band}"
            yield f"private def cert{name} : Cert := ⟨{b-1},{ss},{ts},{rs},{tr},{ws}⟩"
            yield (f"private theorem ok{name} : checks {v} {lower} {upper} {big} "
                   f"cert{name} := by decide +kernel")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", help="print the Lean certificate block")
    args = parser.parse_args()
    stats = Counter()
    block = "\n".join(generate(stats)) + "\n"
    if args.emit:
        print(block, end="")
    else:
        proof = Path(__file__).resolve().parents[2] / "proofs/oeis-a373443.R1.H2.R1.H1.R1.H1.R1.H2.lean"
        require(block.encode() in proof.read_bytes())
        print("Matched all 70 Lean certificate blocks.", dict(stats))
