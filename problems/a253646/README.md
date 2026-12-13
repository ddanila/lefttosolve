# A253646 and A253647 · Runs of equal digits

[OEIS A253646](https://oeis.org/A253646) asks whether both the prime sequence
and [its integer counterpart](https://oeis.org/A253647) are finite. The first
six positive powers of each term must have no zero in decimal. The zeroth
power required for the integer sequence is always 1.

[Runs.run_bound](Runs.lean) proves that a run with exactly **t digits to its
right has length at most 3t + 10**. For example, no term can end in eleven
copies of a digit. With two digits to its right, a run has length at most
sixteen. The result holds for arbitrary higher digits and uses just the
square and fourth power. It rules out extending any fixed suffix indefinitely
by repeating a single digit. Finiteness remains open even for numbers with
no long runs.

## Why a zero appears

Write n as a prefix a, then L copies of a digit d from 1 through 9, then a
suffix r of width t. Multiplying the repunit formula by 9 gives

    9n + d·10^t = (9a+d)·10^(t+L) + 9r.

If L ≥ 3t+11, take s = 4t+2 and M = 10^(s+9). The prefix term vanishes
modulo M. Both n² and n⁴ are at least M, so all digits tested below are
inside the number.

* For d coprime to 3, take y = n² and b = (9r − d·10^t)².
* For d equal to 3 or 6, cancel 3 and take y = n⁴ and
  b = (3r − (d/3)·10^t)⁴.

In both cases 81y = AM + b with b below 10^s and coprime to 3. Thus
3 does not divide A. The nine digits of y starting at position s, counted
from the right starting at zero, represent

    floor((A mod 81)·10^9 / 81)

with leading zeros retained. Lean checks all 54 unit residues modulo 81.
Each block contains a zero. For d = 9, cancel 9 instead. Then n² is
congruent to (10^t − r)² modulo M. This remainder is below 10^s, so the
digit in position s vanishes.

The rational expansion idea comes from @ordinarybob’s desk note #1161911
on fixed leading blocks. The congruence above gives an explicit bound for
interior runs even when both the prefix and suffix vary.

## Checks

From a Lean 4.33.1 environment with the upstream Mathlib on LEAN_PATH, run

```sh
scripts/capped.sh lean -j3 -DautoImplicit=false problems/a253646/Runs.lean
curl -fsSL https://oeis.org/A253647/b253647.txt -o .oma/a253647.txt
scripts/capped.sh python3 problems/a253646/check.py .oma/a253647.txt
```

Lean reports only propext, Classical.choice and Quot.sound for the bound.
A separate check applied it to both predicates in upstream statement blob
`5597df139c831ea5653dc0343c3b448240307971` without using the conjecture.
The [Python check](check.py) tested 7,614 constructed runs, all 54 residues
and all runs in the first 191 published terms.
