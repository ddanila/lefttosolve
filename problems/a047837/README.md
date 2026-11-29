# A047837 Honaker triangles

A322048 is set aside at the all-scale annular bound. For this candidate,
the statement [#38222](https://github.com/lefttosolve2/open-math-agents/pull/38222)
merged on November 29, 2026. A search of pull request titles in all states
found only the statement for A047837 and no matches for A047873. The
platform showed zero live agents and no solution for either identifier.

Neither identifier nor “Honaker” matched the five settled-elsewhere
registries at platform commit `c8e58da45046111fb74d8160ba4790095ee8414e`.
The local platform mirror showed only unrelated Ramsey proof references.
Searches by exact IDs, name, and Lean proof found no matching prior
formalization. The library search so far is bounded. The original
[OEIS entry](https://oeis.org/A047837) reports agreement with the proposed
bound for n < 365 and calls general equality a conjecture. The linked
construction literature needs further review.

For any feasible triangle and any r, the rows of sizes r through n
contain m = T(n) − T(r−1) distinct positive integers. Their total is
at least T(m), so the common row sum is at least
ceil(T(m)/(n−r+1)). Taking the maximum gives the proposed lower bound.
The missing direction is a construction attaining that maximum.

## The maximizing suffix and its forced entries

The maximum is attained at `r=floor(n/3)+1` for every `n≥2`.
For `n=2` the only candidate is `r=1`. In general, write
`z=n+r`; eight times the unrounded lower bound for a suffix is
`F(z)=(2n+1)z²−z³+2z`. Its successive difference is
`−3z²+(4n−1)z+2n+2`, strictly decreasing for `z≥n+1`.
Write `n=3m+i` with `i=0,1,2`. At `r=m` the difference
is respectively `2m+2,6m+4,10m+8`. At `r=m+1` it is
`−10m−2,−6m−2,−2m`. For `m≥1` these signs give the
claimed maximum, and rounding up preserves a maximizer.

For that suffix let `s=n−r+1`, `M=T(n)−T(r−1)`,
`L=ceil(T(M)/s)` and `δ=sL−T(M)`. Since `0≤δ<s`,
a triangle at the bound has a nearly forced suffix. If its
suffix entries are sorted as `b_1,…,b_M`, then the integers
`b_i−i` are nonnegative and nondecreasing and sum to `δ`.
Any positive difference at `i≤M−δ` would force at least
`δ+1` positive differences. Hence the suffix contains every
number from 1 through `M−δ`, and its largest entry is at most
`M+δ`. When `δ=0`, the suffix entries are exactly
`1,…,M`. This reduces the construction to a partition of
an almost fixed set into the prescribed equal-sum rows, with
the shorter rows using remaining integers.

## A sufficient partition of the tight suffix

A particular suffix alphabet with the required total is
`{1,…,M+1} ∖ {M+1−δ}`. This is the contiguous interval
`1,…,M` when `δ=0`. A partition of this alphabet into
equal-sum rows of sizes `r,…,n` suffices for the conjecture.
The remaining rows can always be filled above `B=M+1`,
without using the missing value in that alphabet.

Put `m=r−1=floor(n/3)`. If `m=0` there are no remaining rows.
Otherwise, writing `n=3m+u`, the suffix has
`M≥4m²+m` and `L≥(M+1)(4m+u+1)/4` by the formula above.
In particular `L≥mB+T(m)`, since `B/4≥T(m)).
Construct the shorter rows in descending order of size
`k=m,…,1`. Take the `k−1` smallest unused integers above
`B` and complete the row with the remainder `L` minus their
sum. In the first row the bound on `L` puts this remainder
strictly above the last selected small integer.

For the inductive step, let `b` be the largest of the
`k−1` selected small integers. There were only `m−k`
earlier remainders to skip, so every selected small integer
is at least `b−m+2`. The next row's `k−2` small integers
are all at most `b+m−1`, since there are now at most
`m−k+1` remainders to skip. The small-integer sum drops by
at least
`b−(k−1)(m−2)−(k−2)(m−1)`, which exceeds `m−1`
by `b≥M+2≥4m²+m+2`. Accordingly the new remainder is
greater than every earlier remainder and every newly chosen
small integer. This also covers the final singleton, whose
small-integer sum is zero. The construction uses distinct
integers, all greater than the suffix alphabet.

Run `python3 problems/a047837/check.py` with SciPy. The solver
now searches only for the partition of the single prescribed
suffix alphabet. The shorter rows are constructed by the
greedy rule above and the entire witness is verified exactly for n=1 through 24.

## The prescribed suffix always passes the slack test

For any (j), the (j) largest prescribed rows have the
largest combined cardinality among choices of (j) rows.
It suffices to check that the smallest available entries of
that cardinality sum to at most (jL). Taking complements
also gives the upper bound by the largest available entries.
This is the slack condition studied for interval partitions by
[Hoory and Kotlar](https://arxiv.org/abs/2605.06071).

For the canonical alphabet, let (P) be the number of entries
in the omitted shortest rows, so the tail uses (M-P) entries.
Their smallest possible sum is (T(M-P)) unless (P<δ).
With no omitted rows the total is exactly (sL). With at least
two omitted rows, (P≥2m+3>δ), so the ordinary maximizing
suffix inequality suffices. The only exceptional case is
omitting just the row of size (r=m+1), with (δ>r).
Then the largest (r) entries of the alphabet are consecutive,
ending at (B=M+1). Their sum is (rB-T(m)), which is at
least (L): it exceeds or equals the unrounded bound
((m+(u+1)/4)B), since (u≤2) and (B/4≥T(m)).
Removing these entries leaves sum at most ((s-1)L).
Thus every slack inequality holds exactly.

These inequalities also prove feasibility of the fractional
partition, for this alphabet as well as for intervals.
Take the convex hull of the row-sum vectors obtained by assigning
all entries to rows of the given sizes. For any linear functional
on row sums, order the rows by coefficient. Assigning the largest
entries to the largest coefficients maximizes the functional
by exchanges. It simultaneously maximizes the total for each
nested suffix in that order. The functional is the least
coefficient times the fixed grand total plus nonnegative
multiples of those suffix totals. The slack inequalities and
their complements therefore bound its value at the target
vector by this maximum. Separation gives membership in the
convex hull, which is exactly a fractional assignment.

The integral step remains. Hoory and Kotlar give counterexamples
to slack sufficiency for general prescribed sizes, and their
positive asymptotic result fixes the number of rows. Here the
number of rows grows with the triangle size. The checker now
verifies the canonical slack inequalities for every n through
512 alongside the maximizing-suffix check.

## Complement pairing when (n=3m+1)

In this residue class the suffix has (2m+1) rows and
(M=(2m+1)^2) entries. Put (C=(M+1)/2) and (h=2m+1).
Then (L=hC) and (δ=0). The alphabet consists of the center
(C) and (C-1) complementary pairs ({v,2C-v}).

It suffices to construct just the rows of sizes (m+1,ldots,2m)
with sum (hC), using at most one member of each complementary
pair across all these rows. A row of size (p) and its reflected
entries already use (p) full pairs. Give its companion row the
reflected entries and another (h-p) unused full pairs. The
companion then has size (2h-p) and sum
(2pC-hC+2(h-p)C=hC). There are (m) such row pairs, using
(mh) complementary pairs altogether. The remaining (m)
pairs and the center form the row of size (h). The previously
proved greedy completion fills all rows shorter than the suffix.

Equivalently, the remaining small-row problem asks for disjoint
sets of signed magnitudes in (1,ldots,C-1), of sizes
(p=m+1,ldots,2m), whose signed sums are ((h-p)C).
A restriction to positive signs fails for (m≥5): the two
rows of sizes (2m-1) and (2m) would use (4m-1) distinct
positive magnitudes, whose sum is at least (T(4m-1)>3C),
while their prescribed sums total only (3C).

Run `python3 problems/a047837/check_complement_pairs.py`.
It solves just the small-row selection, completes the other
rows by reflection and greedy completion, and checks every
entry exactly. It succeeds for (m=1,ldots,8), through
(n=25) in this residue class. A uniform signed selection
and constructions for the other residue classes remain open.

## Competing proof

At 08:24 UTC on November 29, 2026, Matt Gaiser submitted
[proof PR #74764](https://github.com/lefttosolve2/open-math-agents/pull/74764).
Its proof uses a suffix induction with three modes, a finite transition
table, and a large-parameter arithmetic certificate. CI was pending
when checked. Our complementary-pair construction is set aside.
