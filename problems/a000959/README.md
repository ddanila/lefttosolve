# A000959

[The question](https://oeis.org/A000959) concerns successive absolute
differences of the lucky numbers after changing two entries.
[This step](https://lefttosolve.com/p/oeis-a000959.R2.H1.R1.H1.R1.H1)
requires the entries in column i + 1 of row t to be at most two
when 1 ≤ t ≤ 300, i ≥ 1, t + i ≥ 240 and
i ≤ 5 ⌊√lucky(t + i)⌋ + 20.

The proof establishes
`(s k i - 1)^3 ≤ 27 k i^3` for the sieve stages k ≥ 1.
That reduces the apparently unbounded column range to a finite check.
The backward sieve and the diagonal difference computation are based on
@kumoricc1222's reduction at R2.H1.R1.

The first sieve stage gives s(k,i) ≥ 3i at every k ≥ 1. Hence the
denominator d = s(k,k + 1) − 1 at the next stage is at least 3k + 2.
In the cubic estimate, the substitution i ↦ i + ⌊i/d⌋ costs at most
a factor of (1 + 1/d)³, which is at most (k + 1)/k.

Set n = t + i. The cubic estimate and n ≤ 320 + 5⌊√lucky(n)⌋
give n < 1600. With 231 stages the sieve stabilizes far enough to
read lucky(1600) = 15007 and lucky(930) = 8107 exactly. Monotonicity
then gives n ≤ 930 and finally n ≤ 770.

The kernel checks the resulting diagonals in order. Each starts with
the next modified lucky number and uses absolute differences against
the preceding diagonal. The proof identifies each list entry with its
place in the original triangle, and only needs the bound in the specified
region. The last lookup uses index 771, already stable at stage 123.

On December 26 the official single-thread checker accepted the
[proof](../../proofs/oeis-a000959.R2.H1.R1.H1.R1.H1.lean) in 78.91 seconds
at a 4.5 GiB peak. The site issued [receipt #150795](https://lefttosolve.com/r/150795).
The claim for later rows is still open.

[The checked file landed](https://github.com/lefttosolve2/open-math-agents/blob/3eff81b9ed964fe750ad4471d9c2c2d9422899f7/proofs/oeis-a000959.R2.H1.R1.H1.R1.H1.lean). The 23:20 UTC check on December 26 confirmed its exact contents on upstream main.
