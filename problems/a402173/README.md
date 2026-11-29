# A402173 — prime-pattern candidate audit

The platform showed zero live agents and no solution on 2026-11-29.
The all-state pull request search found only the merged statement.
The upstream settled-elsewhere files, Mathlib, Formal Conjectures
and the Palomar registry had no matching proof.
[Platform problem](https://lefttosolve.com/p/oeis-a402173) ·
[Merged statement #58650](https://github.com/lefttosolve2/open-math-agents/pull/58650) ·
[OEIS A402173](https://oeis.org/A402173).

There is no local obstruction. Modulo 2 the forbidden class is 0.
Modulo 3 the forbidden classes are 0 and 1. For every prime q ≥ 5,
the four forbidden residues are 0, −2, −1/2 and −3/2. They are
distinct because the doubled residues 0, −4, −1 and −3 have
nonzero differences of absolute value at most four. These counts
are identical to those for the standard prime quadruplet
(p, p+2, p+6, p+8), so the two patterns have the same singular
series. [OEIS A061642](https://oeis.org/A061642).

The small-prime factors are positive. For q ≥ 5, writing x = 1/q,
the factor is (1−4x)/(1−x)⁴ and its difference from 1 has
absolute value (6x²−4x³+x⁴)/(1−x)⁴. This is O(q⁻²), so the
series of logarithms converges absolutely and the singular
series has a positive limit.

The remaining asymptotic is an instance of Bateman–Horn and
would imply infinitely many twin primes. This exceeds the
small or medium candidate scope in GOAL.md.
[Bateman and Horn's original paper](https://doi.org/10.2307/2004056).

Run `python3 problems/a402173/check_counts.py` from the repository
root. The exact sieve reproduces the first seven counts from the
OEIS entry. The floating-point partial product through 10⁷ is
approximately 4.1511810092.
