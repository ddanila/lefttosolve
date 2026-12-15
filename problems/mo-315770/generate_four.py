"""Emit a standalone Lean proof for four-prime support from the interval tree.

A chunk is either an integer interpreted by ShiftedBoxes.decode or a named
theorem. The generator is untrusted. Lean checks the split points, prime
gaps, leaf arithmetic and assembly, including every chunk boundary.
"""

from argparse import ArgumentParser
from bisect import bisect_right
from itertools import pairwise
from pathlib import Path

from four_boxes import sieve

HERE = Path(__file__).resolve().parent
LIMIT = 128
primes = sieve(2_000_000)


def vec(a):
    return "![" + ",".join(map(str, a)) + "]"


def cell(lo, hi, m, f):
    return (
        "(Cell.mk "
        + vec([primes[x] for x in lo])
        + " "
        + vec([primes[x] if x is not None else 0 for x in hi])
        + " "
        + vec(m)
        + " "
        + vec(["true" if x in f else "false" for x in range(4)])
        + ")"
    )


count = 0


def emit(c, term):
    global count
    count += 1
    if submission:
        print("set_option maxHeartbeats 4000000 in")
        print("set_option maxRecDepth 8192 in")
    print(f"theorem t{count} : {c}.safe := {term}")
    return f"t{count}"


def name(t):
    c, _, v = t
    if isinstance(v, str):
        return v
    return emit(c, f"unpacked {hex(v)} (by decide +kernel)")


def visit(lo, hi, m, f):
    c = cell(lo, hi, m, f)
    op = next(source)
    if op == ".":
        return c, 1, 0
    j = int(op) % 4
    if op < "4":
        l = visit(lo, hi, m, f | {j})
        r = visit(lo, hi, m[:j] + [m[j] + 1] + m[j + 1 :], f)
        code = 1 + 2 * j
        bits = 20
        top = f"powerPair {j}"
    else:
        p = primes[lo[j]]
        pivot = p if p < 20 else 2 * p if hi[j] is None else (p + primes[hi[j]]) // 2
        k = bisect_right(primes, pivot) - 1 - j
        w = primes[k : k + 5]
        l = visit(
            lo,
            [
                min(x if x is not None else k + i, k + i) if i <= j else x
                for i, x in enumerate(hi)
            ],
            m,
            f,
        )
        r = visit(
            [max(x, k + i + 1) if i >= j else x for i, x in enumerate(lo)], hi, m, f
        )
        if len(w) != 5 or w[0] >= 2**20 or any(y - x >= 128 for x, y in pairwise(w)):
            raise ValueError("prime window cannot be packed")
        window = w[0] + sum(
            (y - x) << (20 + 7 * i) for i, (x, y) in enumerate(pairwise(w))
        )
        code = 9 + 2 * j + (window << 20)
        bits = 68
        top = f"primePair {j} {window} (by decide +kernel)"
    n = l[1] + r[1]
    if n > LIMIT:
        return c, n, emit(c, f"{top} {name(l)} {name(r)}")
    # Bits 0–3 select the operation and axis. Bits 4–19 store the length
    # of the left subtree. Only prime splits include a 48-bit window.
    length = l[2].bit_length()
    if length >= 65536:
        raise ValueError()
    return c, n, code + (length << 4) + (l[2] << bits) + (r[2] << (bits + length))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--submission", action="store_true", help="emit the OMA solution")
    submission = parser.parse_args().submission
    parent = "R_mo_315770_R1_H2_R3_H2_R1_H2_R1"
    source = iter("".join((HERE / "four.tree").read_text().split()))
    base = (HERE / "Boxes.lean").read_text()
    if submission:
        print(f"import OMAReductions.{parent}")
        base = "".join(
            line for line in base.splitlines(True) if not line.startswith("#print")
        )
    print(base, end="")
    print("namespace ShiftedBoxes")
    if not submission:
        print("set_option maxHeartbeats 4000000\nset_option maxRecDepth 8192")
    t = name(visit(list(range(4)), [None] * 4, [1] * 4, set()))
    print(f"theorem allCells : root.safe := normalize (c := root) {t}")
    if next(source, None) is not None:
        raise ValueError("unused instructions")
    print("""theorem four_prime_sum (p a : Four) (hp : ∀ i, (p i).Prime)
    (ord : StrictMono p) (pos : ∀ i, 0 < a i) :
    ∀ z : ℤ, (∑ d ∈ (value p a).divisors, 1 / ((d : ℚ)+1)) ≠ z :=
  finish allCells p a hp ord pos""")
    if not submission:
        print("#print axioms four_prime_sum")
    print("end ShiftedBoxes")
    if submission:
        print(f"\ntheorem OMA.solution : OMA.{parent}.H1 :=")
        print("  ShiftedBoxes.four_prime_sum")
