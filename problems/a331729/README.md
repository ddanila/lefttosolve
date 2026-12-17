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

## Transferring a gap to earlier terms

Write t < s < h < q < r for five consecutive Ulam numbers and suppose
r ≥ 2h. Set d = q−h. With h at index k+3 for k ≥ 4, the Lean theorem
`transferred` gives

    max(h−s, s−t) ≤ d < t−(h−s).

Both s−d and t−d are terms. There is no term strictly between s−d and
h−d. In particular, a failure after h is impossible if the gap h−s
strictly exceeds all previous gaps. The earlier gap starting at s−d
would have to be at least as large and must end by s.

To see this, any term x in the stated open interval would make q+x
strictly between h+s and 2h. It has no competing pair since h+s is
the largest sum before inserting q. The same argument at x = s gives
q+s ≥ 2h. If q ≥ s+t, the earlier rebound lemma gives r ≤ q+3
since adding q ≥ s+t and q+s ≥ 2h gives 2d ≥ t ≥ 5. But q ≤ h+t and h−t ≥ 5 then give
r < 2h. Thus q < s+t, proving the upper bound. The upstream
`obstruction` lemma now supplies s−d and t−d, and s−d ≤ t gives
the remaining lower bound.

For k ≥ 12, `jump` strengthens the lower bound to d ≥ 5. Otherwise
d, s−t and 2d are all terms, since 1, 2, 3, 4, 6 and 8 are terms.
The representations of s by d+(s−d) and (s−t)+t force d = s−t.
But then 2d+(t−d) is another representation of s. Here t ≥ 13
ensures the smaller summands really are smaller.

Lean 4.33.1 checked both results with only propext, Classical.choice
and Quot.sound. The restrictions still permit an isolated failure
with a large jump and an earlier gap of comparable size.
