"""Reproduce the finite case tree in the three-prime Lean proof."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import isqrt, prod
from pathlib import Path


@cache
def next_prime(p):
    p += 1
    while any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        p += 1
    return p


@cache
def shifted(bases, powers):
    axes = [[p**i for i in range(a + 1)] for p, a in zip(bases, powers)]
    return sum(Fraction(1, prod(term) + 1) for term in product(*axes))


def geometric(p, a):
    if a is None:
        return Fraction(p, p - 1)
    return Fraction(p**(a + 1) - 1, p**a * (p - 1))


def certificate():
    nodes = []
    gaps = set()

    def visit(bases, powers, k, fixed):
        # The first k primes and exponents indexed by fixed are singletons.
        # All other entries give inclusive lower bounds.
        lower = shifted(bases, powers[:k] + (0,) * (3 - k))
        full = prod(geometric(p, a if i in fixed else None)
                    for i, (p, a) in enumerate(zip(bases, powers)))
        upper = shifted(bases, powers) + full - prod(map(geometric, bases, powers))
        if int(lower) == int(upper) and lower.denominator != 1:
            term = f"box {int(lower)} (by decide +kernel)"
        else:
            # Split at the smallest possible new divisor. Index 3 means
            # fixing the next prime or advancing the remaining prime bounds.
            choices = [(bases[i]**(powers[i] + 1), i) for i in range(k) if i not in fixed]
            if k < 3:
                choices.append((bases[k], 3))
            _, i = min(choices)
            if i == 3:
                left = visit(bases, powers, k + 1, fixed)
                advanced = bases[:k] + tuple(map(next_prime, bases[k:]))
                right = visit(advanced, powers, k, fixed)
                gaps.update(bases[k:])
                split = "split" + "PQT"[k] + "".join(
                    f" {advanced[j]} gap{bases[j]}" for j in range(k, 3))
            else:
                left = visit(bases, powers, k, fixed | {i})
                larger = powers[:i] + (powers[i] + 1,) + powers[i + 1:]
                right = visit(bases, larger, k, fixed)
                split = "split" + "ijk"[i]
            term = f"{split} {left} {right}"

        flags = [i < k for i in range(3)] + [i in fixed for i in range(3)]
        args = " ".join(map(str, bases + powers + tuple(flags))).lower()
        name = f"b{len(nodes)}"
        nodes.append(f"private theorem {name} : Safe {args} :=\n  {term}")
        return name

    visit((2, 3, 5), (1, 1, 1), 0, set())
    lines = []
    for p in sorted(gaps):
        q = next_prime(p)
        lines.append(f"private theorem gap{p} : Gap {p} {q} := by")
        if q == p + 1:
            lines.append("  intro x _ h; exact h")
        else:
            join = "; " if q == p + 2 else " <;> "
            lines.append(f"  intro x hx h; by_contra! hlt; interval_cases x{join}norm_num at hx")
    return "\n".join(lines + [""] + nodes)


if __name__ == "__main__":
    proof = Path(__file__).resolve().parents[2] / "proofs/mo-315770.R1.H2.R3.H2.R1.H1.lean"
    source = proof.read_text()
    expected = source[source.index("private theorem gap2 "):source.index("theorem three_prime_sum")]
    if certificate() + "\n\n" != expected:
        raise SystemExit("Generated certificate differs from the Lean proof")
    print("Three-prime certificate matches the Lean proof")
