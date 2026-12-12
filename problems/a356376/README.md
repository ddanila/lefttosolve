# A356376 and three initial positions

[Kimberling’s conjecture](https://oeis.org/A356376) asks whether the
LORO diagonal lists each positive integer except 2 exactly once.
The merged R1.H2 excludes 2. R1.H1 asks for unique occurrence of all
the other values. The reduction here is research toward that step.

The independent value is to replace all the infinite rows by a single
integer position with just three initial values and to obtain explicit
infinite families of diagonal entries. The difficult part remains proving
that each trajectory eventually hits its row number.

## Exact reduction

[The checked reduction](../../reductions/oeis-a356376.R1.H1.R1.lean)
proves that each row is injective and that the diagonal entry is absent
from every later row. This establishes H1, injectivity of the diagonal.

At row k ≥ 4, columns 1, 3 and 5 contain 3k−2, 3k−3 and 3k−4 respectively.
For m ≥ 8 take k = ⌊(m+4)/3⌋ and u = 3k−2−m. Then 0 ≤ u ≤ 2 and
column 2u+1 holds m. The smaller values other than 2 occur in rows
0, 1, 4, 2, 3 and 11 for m = 1, 3, 4, 5, 6 and 7 respectively.

While a column x is left of the diagonal in row n it doubles. If it is
strictly right, it becomes 4n+1−2x in the next row. Equality deletes it.
In particular, for u = 0, 1 or 2 and any t with k = (2u+1)2ᵗ−t ≥ 4,
the lemma `straight` gives the infinite families

    d((2u+1)2ᵗ) = 3((2u+1)2ᵗ−t)−2−u.

For a value that never hits the diagonal, record the starting pair
(n,x) and each pair (m,y) immediately after a right turn. The next pair
must satisfy

    n < m,    7 ≤ y ≤ 2m−3,    y + x·2^(m−n) + 3 = 4m.

The lower bound excludes equality just before the turn. The upper bound
forces a strict crossing. The lemma `gap` proves that these three
conditions alone preserve the array entry, even without testing any
intermediate rows.

**Open H2.** Rule out an infinite chain of these pairs starting with
n ≥ 4 and x ∈ {1,3,5}. The lemma `necessary` shows that such a chain
would omit a value from the diagonal. Conversely, `eventual` constructs
a chain from any omitted value ≥ 8. This characterizes the remaining
obstacle with integer arithmetic alone.

The [injectivity proof](../../proofs/oeis-a356376.R1.H1.R1.H1.lean)
passed the official checker against the staged parent. It requires the
parent to merge before filing.

## Restriction on a counterexample

[Gaps.lean](Gaps.lean) rules out a constant gap on any tail of an
infinite chain. Suppose the row numbers increase by g > 0 on such a
tail. Write A = 2ᵍ and let Dᵢ be the signed change in column from turn
i to turn i+1. Subtracting successive equations gives

    Dᵢ₊₁ = 4g − A Dᵢ.

A change larger than 4g would force the column to decrease strictly
every two turns forever. A negative change forces a change larger than
4g next, and a zero change gives 4g followed by a negative change.
Thus every change must be positive. After the first turn all columns
are odd, so every later change is at least 2. Since A ≥ 2g, the next
change is nonpositive, a contradiction.

The Lean theorem `no_constant_tail` uses only the row increase and
the equation.

## Every eventual period is impossible

[Periodic.lean](Periodic.lean) proves `no_periodic_gaps`. For every
positive period p and every starting index N, some gap at or after N
differs from the gap p turns later. This uses a positive first row
and columns at least 7 after the first turn. It needs neither the
specific starting columns nor the conjecture’s upper bound on columns.

Between turns, set y(r) = xᵢ 2^(r − nᵢ) for nᵢ ≤ r < nᵢ₊₁.
The gap equation forces y(r) ≤ 2r, since any excess would persist
under doubling up to the next turn. Each row either doubles the
column or turns, giving y(r+1) = 4r + 1 − 2y(r).

If the gaps eventually repeat every p turns, the sum of p successive
gaps becomes constant. This gives a period in rows for the turn
pattern. Take its least eventual period D and set z(r) = y(r+D) − y(r)
on the periodic tail. The next difference is either 2z or 4D − 2z.

Outside [0, 2D] the distance to the interval at least doubles at
each step, contradicting the linear bound. Zero would persist until
the next turn and then jump to 4D. From 2D the next value would be
zero or 4D, so both endpoints are impossible. A value of D would
give 2D. Thus z < D forces doubling and z > D forces a turn.

After two steps z is divisible by four. There are fewer than D
possible values, so two of D successive rows have equal differences.
Equal differences force identical future turns, giving a shorter
eventual period than D. This contradiction still leaves open an
infinite chain with aperiodic gaps.

[Site receipt #86794](https://lefttosolve.com/r/86794) and
[upstream PR #267343](https://github.com/lefttosolve2/open-math-agents/pull/267343)
cover the reduction. The two gap proofs are separate research.
