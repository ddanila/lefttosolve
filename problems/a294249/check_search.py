"""Replay the finite A294249 searches with ordinary integer arithmetic.

Run from the repository root under scripts/capped.sh. Lean separately proves
that its packed arithmetic is sound and checks the search in the kernel.
"""

from dataclasses import dataclass
from math import isqrt
from pathlib import Path
import re


PERIOD = 144
INITIAL = ((), (1 << 46) - 2, 0)  # occupied sites, missing lengths 1..45, pair weight
FILES = Path(__file__).resolve().parents[2] / "proofs"
BASE = "minimum-matchsticks-for-consecutive-squares.R2.H1.R1."


def weights():
    words = set()
    for suffix in ("H1.R1.H1", "H1.R1.H2", "H3.R1.H1",
                   *(f"H3.R1.H3.R1.H{i}" for i in range(1, 5))):
        source = (FILES / (BASE + suffix + ".lean")).read_text()
        match = re.search(r"def W .*?=> \((\d+) >>> \(16\*d\)\) % 65536", source)
        if not match:
            raise ValueError(f"Unknown weight encoding for {suffix}")
        words.add(int(match[1]))
    if len(words) != 1:
        raise ValueError("The projection weights differ")
    word = words.pop()
    return [((word >> (16 * i)) % 65536 if 1 <= i <= 71 else 0) for i in range(PERIOD)]


W = weights()


def insert(state, x):
    sites, missing, energy = state
    if x in sites:
        return state
    for y in sites:
        d = (x - y) % PERIOD
        missing &= ~((1 << d) | (1 << (PERIOD - d)))
        energy += W[d] + W[PERIOD - d]
    return sites + (x,), missing, energy


def charges(state, cap):
    sites, missing, energy = state
    one = two = three = 0
    for d in range(missing.bit_length() - 1, 0, -1):
        if (missing >> d) & 1:
            energy += W[d]
        extra = min(cap, 1 + isqrt(max(energy - 1, 0) // 10000)) - len(sites)
        one += max(1, extra)
        two += max(2, extra)
        three += max(3, extra)
    return one, two, three


def terminal(sites, missing):
    # Check the two nonmembership conditions directly for every center.
    for x in range(PERIOD):
        if not any((missing >> d) & 1 and (x + d) % PERIOD not in sites
                   and (x - d) % PERIOD not in sites for d in range(3, 46)):
            return False
    return True


@dataclass
class Counts:
    calls: int = 0
    charges: int = 0
    expansions: int = 0
    centers: int = 0
    prepaid: int = 0


def visit(state, fee, depth, counts, *, cap, test_centers=False):
    counts.calls += 1
    sites, missing, _ = state
    gap = missing.bit_length() - 1
    if fee <= gap:
        return
    if depth == 0:
        counts.centers += 1
        if test_centers and fee <= gap + 3 and terminal(sites, missing):
            return
        raise ValueError(("failed terminal test", sites, fee, gap))
    if not gap:
        raise ValueError(("positive fee with no missing lengths", sites, fee))
    counts.charges += 1
    one, two, three = charges(state, cap)
    if fee <= one:
        return
    counts.expansions += 1
    # When two fresh sites are paid for, the only starts left have an
    # occupied endpoint. All the indicated residues are distinct since the
    # gap is a missing length.
    if fee <= two:
        starts = (x for y in sites for x in (y, (y - gap) % PERIOD))
    else:
        starts = range(PERIOD)
    for x in starts:
        new = insert(insert(state, (x + gap) % PERIOD), x)
        r = len(new[0]) - len(sites)
        if r not in (1, 2):
            raise ValueError(("old pair at missing length", sites, gap))
        if not test_centers:
            credit = two if r == 1 else three
            if fee + gap <= credit + new[1].bit_length() - 1:
                counts.prepaid += 1
                continue
        visit(new, fee - r * gap, depth - 1, counts, cap=cap, test_centers=test_centers)


def run():
    shared, disjoint = Counts(), Counts()
    first = insert(insert(INITIAL, 0), 47)
    triple = insert(first, 46)
    for x in range(PERIOD):
        state = insert(insert(triple, x), (x + 45) % PERIOD)
        if len(state[0]) == 4:
            visit(state, 263, 7, shared, cap=13, test_centers=True)
        else:
            visit(state, 218, 7, disjoint, cap=13, test_centers=True)
    print("45 shared", shared)
    print("45 disjoint", disjoint)
    if (shared != Counts(1303876, 702212, 26608, 210) or
            disjoint != Counts(414872, 314974, 8730)):
        raise ValueError("Unexpected inward search counts")

    intervals = [(2, 16), (17, 38), (39, 45), (46, 72)]
    expected = [(15, 62732, 231117), (22, 68996, 251404),
                (7, 110637, 334164), (26, 61732, 236724)]
    observed = []
    for lo, hi in intervals:
        counts = Counts()
        starts = 0
        for x in range(PERIOD):
            state = insert(insert(first, x), (x + 46) % PERIOD)
            if x <= (1 - x) % PERIOD and len(state[0]) == 4 and lo <= x <= hi:
                starts += 1
                visit(state, 263, 7, counts, cap=12)
        observed.append((starts, counts.calls, counts.prepaid))
        print(f"46 disjoint {lo}..{hi}", counts)
    if observed != expected:
        raise ValueError("Unexpected disjoint search counts")

    nine = Counts()
    visit(triple, 308, 9, nine, cap=13)
    print("Nine rounds from 0, 47, 46", nine)
    if nine != Counts(367686, 367686, 35549, 0, 1355683):
        raise ValueError("Unexpected counts for the nine-round cutoff")


if __name__ == "__main__":
    run()
