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
passed the official checker again against the merged parent. [PR #276434](https://github.com/lefttosolve2/open-math-agents/pull/276434)
by @derek1403 merged on December 13 and covers this child. The open
[batch #276846](https://github.com/lefttosolve2/open-math-agents/pull/276846)
proposes a further reduction of H2.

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

## How long can a finite repetition last?

[Blocks.lean](Blocks.lean) proves `three_copies`. Start at any turn.
Suppose the next 3p gaps consist of three copies of the same p gaps,
where p is positive. Write D for the number of rows spanned by one
copy and R for the last row of the third copy. Then

    D < 4 ⌊log₂(2R)⌋ + 16.

For example, through row 1,000,000 a repeated block of this kind
spans at most 95 rows per copy. The theorem needs the recurrence
only through R. Its first column may be any positive value. A Lean
application to the negation of H2 at reduction blob `3331ce15d1`
verified the bound at every starting index.

The key is a finite version of the difference argument. Let L count
the row transitions and let every column be positive and below 2ᵏ.
For any period D of the turn pattern, `short_blocks` gives

    L < 2D + ⌊D/2⌋ + 2k + 6.

To see why, assume a violation and use the shortest period. Leave k
transitions at the end to detect a difference escaping [0, 2D].
Leave another k to rule out zero, since with zero difference a turn
would force escape and uninterrupted doubling would exceed the column
bound. After the first two transitions the positive differences are
multiples of four. At most ⌊D/2⌋ values remain.

Two equal differences therefore occur within ⌊D/2⌋ rows of one
another. The remaining room lets us follow their identical turns for
a full D rows. The lemma `propagate` uses the original period to copy
this agreement both forward and backward to the ends of the word.
This contradicts minimality. Interpolating between turns and putting
L = 3D and k = ⌊log₂(2R)⌋ + 1 gives the stated bound.

The open issue is whether an infinite trajectory must contain such
long repetitions. Aperiodicity alone does not force them.

[Site receipt #86794](https://lefttosolve.com/r/86794) and
[upstream PR #267343](https://github.com/lefttosolve2/open-math-agents/pull/267343)
cover the reduction. The gap proofs are separate research.

## Separated blocks

This is a paper argument using the checked `short_blocks` theorem. The
extension to separated blocks has not been formalized in Lean.

Suppose two length $L$ blocks of row turns agree at distance $D=2^m d$
with $d>0$. They need not overlap. Suppose all columns through the ends
of both blocks lie strictly between zero and $2^k$. Then

$$
L < m + 2d + 4k + 12.
$$

Write $z_i$ for the later column minus the earlier column at offset $i$.
The common turn bit gives either $z_{i+1}=2z_i$ or
$z_{i+1}=4D-2z_i$. Both choices preserve divisibility by $2^{m+2}$
once attained, and each increases the guaranteed power of two by one
until then. Thus $2^{m+2}$ divides $z_i$ for $i\ge m+2$.

As in `short_blocks`, if at least $k$ transitions remain, $z_i$ lies in
$[0,2D]$. Otherwise distance from that interval at least doubles for
$k$ steps, impossible since the columns are strictly between 0 and
$2^k$. With $2k$ transitions remaining, zero is impossible. A turn in
the first $k$ transitions would take zero to $4D$, and without a turn
the earlier column would double $k$ times. With $2k+1$ transitions
remaining the upper endpoint is impossible too, since its successors
are zero and $4D$. Therefore, whenever $i+2k+2\le L$, the next difference
must be strictly interior. This forces doubling if $z_i<D$ and a turn
if $z_i>D$, and excludes equality.

Assume $L\ge m+2d+4k+12$. From offset $m+2$ through
$m+2+\lfloor d/2\rfloor$ there are only $\lfloor d/2\rfloor$
possible positive multiples of $2^{m+2}$ at most $2D$. Two offsets
$i<j$ must agree in difference. Equal differences force the same turn
and the same next difference, so the block from $i$ up to but excluding
$L-2k-2$ has period $q=j-i$. Its length is at least
$2d-\lfloor d/2\rfloor+2k+8$. Yet `short_blocks` gives a strict upper
bound $2q+\lfloor q/2\rfloor+2k+6$ with $q\le d/2$, a contradiction.

Consequently an infinite surviving row turn word cannot be generated
by a finite automaton reading row indices in binary, most significant
digit first. If there are $s$ states, two positive indices among
$1,\ldots,s+1$ reach the same state. Appending all $m$-bit suffixes
gives equal length $2^m$ blocks at distance $2^m d$ for fixed $d\le s$.
For large $m$ these rows lie beyond the initial row. The column bound
$2r$ at row $r$ lets us take $k=m+C$ for a fixed $C$, contradicting
the displayed estimate for large $m$. The argument does not imply
that a surviving trajectory must have such an automaton.

## No automatic turn word in any integer base

Suppose an infinite surviving trajectory has column x(r) at row r.
Write T(r) for its turn decision. No finite automaton reading the
digits of r from most to least significant in **any** integer base
b ≥ 2 can output T(r), even if we only ask for agreement on a tail.

[Scaling.lean](Scaling.lean) checks the two algebraic steps below.
The assembly with automata and the growth estimates is a paper proof.
Unlike the separated-block argument this works for odd bases too.

### Nested copies

After reading 1 and then a sequence of zeros, the automaton must
return to some state after h more zeros, for some h > 0. Say that
state is reached after s zeros. Set A = b^s, B = b^h and r_t = A B^t.
For 0 ≤ i < B^t, the digits of r_t+i are 1 followed by s zeros and
the ht-digit expansion of i padded on the left with zeros. At the
next scale the additional h zeros leave the state unchanged.
Consequently all the blocks starting at r_t of length B^t are
prefixes of a single infinite word U, once r_t is in the tail.

### Exact scaling

Compare the three blocks starting at r_t, r_(t+1) and r_(t+2) over
their common length L = B^t. Denote the columns at offset i by x_i,
y_i and z_i. The quantity

    z_i − y_i − B(y_i − x_i)

doubles on a straight step and multiplies by −2 on a turn. In the
latter case the affine terms cancel because the row differences have
ratio B. At offset L all three columns are between zero and
M = 2(r_(t+2)+L), so the absolute defect is at most (B+1)M.
For all sufficiently large t this is less than 2^L since M is a
constant times L. Integrality forces the initial defect to vanish
(`scaling`).

Fix such a starting scale t₀. Write D = r_(t₀+1) − r_t₀ and
w(0) = x(r_(t₀+1)) − x(r_t₀). Define w(i+1) to be 2w(i) on a
straight step of U and 4D−2w(i) on a turn. For t = t₀+j we have

    x(r_(t+1)+i) − x(r_t+i) = B^j w(i)    for 0 ≤ i ≤ B^t.

At i = 0 this follows by iterating the vanishing defect. For other
offsets subtract the column recurrences using the common decisions.
For fixed i, summing over consecutive scales shows that
x(r_t+i) − r_t w(i)/D is constant for all sufficiently large t.
Dividing by r_t and using 0 < x(r_t+i) < 2(r_t+i) yields
0 ≤ w(i) ≤ 2D for every i.

### Contradiction

The Lean theorem `slope_period` proves that U is eventually periodic.
If w hits zero it stays there, forcing straight steps. Otherwise it
cannot hit 2D, since the next value would be zero or out of bounds.
Each current value then determines the turn uniquely, and the finite
set of possible values forces a repetition.

Let a and p be the start and period of that tail of U. This gives
B^t−a consecutive transitions of period p starting at r_t+a in the
original trajectory for all sufficiently large t. Take k linear in t
with 2^k > 2(r_t+B^t). The checked `short_blocks` bound requires

    B^t − a < 2p + ⌊p/2⌋ + 2k + 6,

which fails for large t. This excludes automatic turn words. The
remaining problem is to rule out trajectories with nonautomatic turns.

With Mathlib on LEAN_PATH, run
`scripts/capped.sh lean -j2 -DautoImplicit=false problems/a356376/Scaling.lean`.
Lean 4.33.1 reports only propext, Classical.choice and Quot.sound for
both lemmas.
