"""Independently verify the 16 residue classes in (2·3^18, 2·3^19].

For k >= 0, Euler's theorem gives the period 2·3^k modulo 3^(k+1).
At each lift, compute the residue from scratch and discard an entire
progression when the next ternary digit is 2. At the final level there
is only one exponent per residue, with zero denoting the upper endpoint.
"""
import ast
import re
from collections import Counter
from pathlib import Path


START = (0, 2, 8, 20, 24, 26, 54, 56, 62, 72, 74, 78, 80, 96, 126, 150)
LOWER = 2 * 3**18
UPPER = 2 * 3**19


def first_two(n):
    value = pow(2, n, 3**80)
    for position in range(80):
        value, digit = divmod(value, 3)
        if digit == 2:
            return position
    raise AssertionError(f"no 2 in first 80 places at {n}")


def verify():
    survivors = list(START)
    total = sum((UPPER - r) // 162 - (LOWER - r) // 162 for r in START)
    removed = 0
    period = 162
    for k in range(5, 19):
        previous, survivors = survivors, []
        for r in previous:
            for a in range(r, 3 * period, period):
                if pow(2, a, 3**(k+1)) // 3**k == 2:
                    removed += (UPPER - a) // (3 * period) - (LOWER - a) // (3 * period)
                else:
                    survivors.append(a)
        assert len(survivors) == 2 * len(previous)
        period *= 3
    assert period == LOWER
    assert len(survivors) * 2 + removed == total
    counts = Counter()
    exceptions = []
    for r in survivors:
        # For residue 0 the first and last endpoints agree modulo LOWER.
        first = r + LOWER if r else UPPER
        for n in (first, r + 2 * LOWER):
            assert LOWER < n <= UPPER and n % 162 in START
            digit = first_two(n)
            counts[digit] += 1
            if digit >= 39:
                exceptions.append(n)
    print(total, "exponents,", removed, "settled below position 19")
    print(sum(counts.values()), "direct tests,", len(exceptions), "need more than 39 digits")
    print("Maximum first index", max(counts), "endpoint index", first_two(UPPER))
    assert total == 153_055_008 and removed == 152_530_720
    assert max(counts) == 53 and first_two(UPPER) == 21
    assert len(exceptions) == 183
    return sorted(exceptions)


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[2]
    proof = root / "proofs" / "Arxiv.2107.12475.CollatzLike.R1.H2.R3.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1.lean"
    source = proof.read_text()
    table = re.search(r"private def allExc : List ℕ := (\[.*\])", source)
    assert table is not None
    exceptions = verify()
    assert ast.literal_eval(table[1]) == exceptions
    batches = re.findall(r"private theorem t_(\d+) : sub11 (\[.*?\]) (\d+) :=", source)
    assert len(batches) == 1024
    observed = []
    for name, items, r in batches:
        assert name == r
        for n in ast.literal_eval(items):
            assert n % (2 * 3**10) == int(r)
            observed.append(n)
    assert sorted(observed) == exceptions
    print("Both exception tables agree with direct modular powering.")
