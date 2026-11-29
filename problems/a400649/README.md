# A400649 — Newton first-hit differences

The platform reported zero live agents and no solution on
2026-11-29. The all-state PR search found only the merged
statement. Searches of the settled-elsewhere files, Mathlib,
Formal Conjectures and Palomar found no matching proof.
The exact target asks for infinitely many adjacent indices
where the first-hit time decreases by one.
[Merged statement #47241](https://github.com/lefttosolve2/open-math-agents/pull/47241) ·
[OEIS A400649](https://oeis.org/A400649).

For a state q+d, one step leaves the gap
`floor(d² / (2(q+d)))`. This function is increasing in d
and decreasing in q. Positive gaps strictly decrease along
an orbit, so a first hit always exists.

The gaps at q and q+1 can be coupled. If the gap at q is at
most one greater than the gap at q+1, it stays within that
bound after another step. The reason is that the comparison
between gap functions at d+1 and d has a common denominator,
and the numerator difference is smaller than that denominator.
When q+1 hits its root, q therefore needs at most one more step.
For the other direction, the first step at q+1 leaves a gap
no greater than the initial gap at q for q ≥ 2. Monotonicity
then gives the reverse bound, with q = 1 checked directly.

Lean verifies both bounds against the exact merged statement.
Consequently the target is equivalent to infinitely many
strict decreases of any size. The infinitude remains open.
The local Python check verifies the first two dip indices
by exhaustive search through q = 99,999 and checks the first
14 published examples individually by exact arithmetic.

Run `python3 problems/a400649/check_dips.py` to reproduce the check.
