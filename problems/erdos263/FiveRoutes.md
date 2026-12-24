# Five approaches to Erdős 263(i)

The largest concrete reduction is [the residue-field test](Paths.md).
It removes 206 of the previous 208 unbounded families within the
chosen range. The strongest new Lean criterion for the oscillating
branch is the moving-order estimate below. Neither establishes that
a hypothetical rational example must have a cubic tail.

The scores are research priorities, on a 0–5 scale. They weight
assumptions removed (35%), rigorous result (25%), relevance to the
obstruction (15%), scope beyond finite searches (15%) and ease of
Lean verification (10%). They are judgments, not probabilities.

| Direction | Removal | Result | Relevance | Scope | Lean | Weighted |
|---|---:|---:|---:|---:|---:|---:|
| Moving differences | 4 | 5 | 4 | 5 | 5 | 4.50 |
| Entire backward tree | 5 | 4 | 4 | 4 | 2 | 4.15 |
| Prime survival at pivots | 3 | 5 | 4 | 5 | 5 | 4.15 |
| Collision multiplicity | 2 | 5 | 3 | 5 | 5 | 3.65 |
| Generating functions | 2 | 4 | 2 | 5 | 3 | 3.05 |

## Moving differences

Keep [the original prefix](OriginSignal.md). Under rationality write
$X_i=qZ_i+R_i$ with $R_i>0$ tending to zero. Let $E$ shift by one,
$D=\prod_{j=1}^r(1-E^{l_j})$ for arbitrary positive lags, and
$A_i=2^{2^i}$. [MovingOrder.lean](MovingOrder.lean) proves uniformly
at all sufficiently large $i$ and $8r\le A_i$ that

$$R_i/2\le R_i-rR_{i+1}\le DR_i\le R_i,\qquad
qDZ_i=DX_i-DR_i,\quad G_i\mid DX_i.$$

Indeed $A_iR_{i+1}\le4R_i$ eventually. Induct on the list, subtracting
a nonnegative shifted error bounded by $R_{i+1}$ at each step.
The integer $DX_i$ equals $\lceil qDZ_i\rceil$. Consequently arbitrarily
late nonnegative values of $DZ_i$ arbitrarily close to zero imply
irrationality, even when both the order and all lags change.
This covers logarithmic, square-root, linear and dyadic orders.
For unit lags and $r=p^a$, reduce the binomial identity modulo $p$.
When $p\mid P_i$, the prefix recurrence gives

$$\lceil qDZ_i\rceil\equiv X_i-X_{i+r}
\equiv (1-\prod_{j=i}^{i+r-1}b_j)X_i\pmod p.$$

This last congruence is a paper consequence. A negative difference
can still have ceiling zero.

**Separation from fixed orders.** Let $S$ start at 4 and repeatedly
cube its last entry. Set
$F_i=1+2^{-i}+\sum_{k\in S, k\le i}\binom ik/k!$.
Then $F_{i+1}/F_i\to1$. Terms with $k>i^{2/3}$ are negligible even
at $i+1$ by $((i+1)e^2/k^2)^k$, and the other binomial ratios
converge uniformly to one. In particular $F_i=\exp(o(i))$.
Use the [rounding construction](OriginScale.md) with
$g_i=\sum_{j\ge0}2^{-j-1}\log(F_{i+j+1}/F_{i+j})=o(1)$.
Even ordinary upward rounding of $A_i e^{g_i}$ suffices here.
Since $2g_i-g_{i+1}=\log(F_{i+1}/F_i)$, summing log errors from $i$
onwards gives $Z_i=K F_i(1+O(1/A_i))$ for some $K>0$.

At $i=k^2$, $k\in S$, take $r=k+1$. The next index $k^3$ is beyond
$i+r$, so the polynomial part vanishes under $(1-E)^r$ and the
remaining difference is $2^{-i-r}$. Rounding contributes at most
$O(2^r\exp(o(i))/A_i)=o(2^{-i-r})$. Thus these are actual inputs
certified by the moving test. Every fixed positive order forward
difference instead tends to positive infinity by Pascal's identity
and any fixed term of larger degree. To obtain logarithmic orders
in this construction choose the next index $2^{2k}$ and $i=2^k$.
The same proof works with order $k+1$. Linear or next-dyadic orders
at $k^2$ work since the window still ends before $k^3$ for large $k$.

## Collision multiplicity and prime survival

[CollisionMass.lean](CollisionMass.lean) gives one fibre of at least
$2^n/((n+1)(nM+1)^d)$ subsets among $n$ positions with shifted entries
bounded by $M$. They agree in size and all $d$ shifted sums. If
$d\log(nM)=o(n)$ this gives affine dimension $n-o(n)$ over the
rationals, since projection onto independent coordinates is injective
on the affine span. The differences span relations common to the
overlapping rows. This supplies no bound on their support lengths.

The polynomial concentration required in [inverse Littlewood–Offord
theory](https://arxiv.org/abs/0902.2357) does not follow from slow
growth. For $m^2\le i<(m+1)^2$, round $e^{2\sqrt i}$ up to a multiple
of $2^m$, then add $2^{i-m^2}$ in the first $m$ positions only.
Consecutive ratios tend to one. Every sufficiently large $[n,2n)$
contains such a complete block with $m\asymp\sqrt n$. Condition on
all other fair subset choices. The first $m$ bits are determined by
the sum modulo $2^m$, so every atom has mass at most $2^{-m}$.
This is a control for the growth bound alone.

[PrimePivot.lean](PrimePivot.lean) adds an arithmetic restriction to
[the pivot theorem](Cancellation.md). If $i$ is a pivot for $d$ shifts,
$j=i+k$, $0\le k<d$, and $p\mid P_j$, then $p\mid X_{j+1}$ forces
$p\mid X_j$. All later entries vanish modulo $p$, leaving only the
pivot in the shifted identity. In particular if a prime first divides
$b_h$ with $p\nmid qP_h$, then $X_{h+1}\equiv-qP_h\ne0$.
Until its next occurrence at $b_j$ the recurrence multiplies by units.
At $j+1$ it vanishes. Hence every available index from $j-d+1$ to
$j$ is a nonpivot. Apply the previous nonpivot bound to the **union**
of these intervals. Many primes may disappear together, and primes
that never recur contribute nothing.

## Generating functions

Write $F_Y(t)=\sum Y_it^i$. Under rationality $F_R$ is entire by the
error estimate and $F_X=qF_Z+F_R$. The integer series $F_X$ has radius
one by positivity and consecutive ratios. The [Pólya–Carlson
dichotomy](https://eprints.whiterose.ac.uk/id/eprint/104959/1/PolyaCarsonFinal.pdf)
gives rationality or a natural boundary, shared in the latter case
by $F_Z$. Finite Hankel rank gives a constant-coefficient recurrence
by dependence of successive columns. It does not follow from large
finite collision fibres. For instance $(i+1)^2+1_{i\text{ square}}$
has the same ratio limit and infinite rank, since arbitrarily long
zero runs in the indicator cannot precede another one under such a
recurrence.

**An independent input criterion.** Suppose some fixed nonzero list
of integer polynomials $c_j$ gives $\sum_j c_j(i) Z_{i+j}=0$ at
infinitely many indices. Then the reciprocal series is irrational.
Otherwise the same combination of $X$ would equal the combination
of $R$, an integer tending to zero. At the first nonzero polynomial
the absolute contribution is eventually at least $R_{i+j}$, while
the entire later sum is $o(R_{i+j})$ by rapid decay. This contradicts
vanishing. In particular a D-finite $F_Z$ over the rationals suffices
by coefficient extraction. Analytic continuation alone does not give
this recurrence. This criterion is on paper.

## Decision

For the unrestricted branch, try to force a small nonnegative mixed
difference using lags ending at the nonpivot intervals above. First
test whether an infinite sequence can satisfy the exact prefix
recurrence while every such difference stays negative or separated
from zero. The sparse example shows why fixing the order in advance
loses information. For cubic tails the next specific target is the
2-adic configuration at 72, where $v_2(A)=3$ falls outside the
[distant-root argument](RepeatedPrime.md). Extending a finite prime
list alone cannot address unbounded leading coefficients.
