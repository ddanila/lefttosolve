# Spacing of possible failures in A331729

[The question](https://oeis.org/A331729) asks for two consecutive Ulam
numbers in every open interval (m,2m) for integers m > 4.
[Spacing.lean](Spacing.lean) proves three related results.

- For n ≥ 7, a failure u(n+2) ≥ 2u(n) forces u(n+3) ≤ u(n+2)+3.
  The two-step inequality then holds at both n+1 and n+2.
- For every n ≥ 3, u(n+3) < 3u(n). Thus (m,3m) contains at least three
  consecutive Ulam numbers for every integer m ≥ 3. At m = 2 only
  3 and 4 lie in (2,6).
- If (m,2m) lacks a pair for m > 4, then (2m,4m) contains a pair.
  Unless 2m is itself a term, (2m,3m) suffices.

## Why the short gap is forced

Write s,h,q,r for four consecutive terms ending at r = u(n+2).
Suppose r ≥ 2h. Any old representation of r+i for positive i must
use q since the largest sum without q is h+s. If the sequence skips
r+1, r+2 and r+3, the new representations using r must all have
competitors. Hence e+1,e+2,e+3 are terms, where e = r−q. But
e+3 = 1+(e+2) = 2+(e+1). The third-largest-term sum bound and
the separation of triples give e ≥ 5, so both pairs are valid.
This contradicts uniqueness.

When r < 2h the next term is at most r+h < 3h. Otherwise use the
short gap and r ≤ q+s with q ≤ h+u(n−2) and u(n−2)+4 < h.
The same estimates with shifted indices give the spacing result.
For the interval arguments use the first term above m. The equality
case r = 2m needs both of the next terms because the intervals are open.

## Verification

The auxiliary uniqueness, forced-pair and separation arguments are
adapted from [@rongou's PR](https://github.com/lefttosolve2/open-math-agents/pull/205115).
Lean 4.33.1 checked all four printed theorems with only propext,
Classical.choice and Quot.sound. Build these upstream files under
the indicated module names, then run lake env lean on Spacing.lean
under scripts/capped.sh.

| File | Blob prefix | Module |
| --- | --- | --- |
| statements/oeis-a331729.lean | e062fd5221 | OMAStatements.S_oeis_a331729 |
| reductions/oeis-a331729.R1.lean | 30b925b34c | OMAReductions.R_oeis_a331729_R1 |
| reductions/oeis-a331729.R1.H2.R1.lean | dff016870c | OMAReductions.R_oeis_a331729_R1_H2_R1 |
| proofs/oeis-a331729.R1.H1.lean | 5743c69be8 | OMAStatements.A331729Base |

A single isolated failure is still possible under these bounds.
