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
