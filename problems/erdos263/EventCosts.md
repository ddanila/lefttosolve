# What a local determinant event can cost

For Erdős 263(i), write $Y_i$ for the positive scaled heights,
$H_i=Y_iY_{i+2}-Y_{i+1}^2$ and $D_i$ for the three by three consecutive
Hankel determinant. The [earlier result](Singleton.md) forces infinitely
many nonzero $D_i$ on a convergent surviving seed.

## A quantitative event on every rational counterexample

Let $M_i$ be the largest absolute jump between adjacent heights in the
five entries $Y_i,\ldots,Y_{i+4}$. The following must occur infinitely often.

$$Y_i\le |D_i|+32M_i^3.$$

[OrbitBudget](OrbitBudget.lean) proves this for scaled heights.
[DecodedBudget](DecodedBudget.lean) proves it separately for the reduced
numerators $u_i$, with both $D_i$ and $M_i$ recomputed on those numerators.
In particular, use [the decoder](HistoryDecode.lean) on the given inputs.
If the strict reverse inequality holds eventually for its outputs,
the sum is irrational. A sufficient condition is $|D_i|=o(u_i)$ and
$M_i=o(u_i^{1/3})$ for eventually positive decoded heights.

Here is the proof of [the underlying integer lemma](EventBudget.lean).
Write $e_i=Y_{i+1}-Y_i$ and $c_i=e_{i+1}-e_i$. Expanding in differences
as below gives

$$|D_i-Y_i(c_i c_{i+2}-c_{i+1}^2)|\le32M_i^3.$$

The three remainder terms cost at most $8M_i^3$, $16M_i^3$ and
$8M_i^3$. If the event never occurs on a tail, integrality forces
$c_ic_{i+2}=c_{i+1}^2$ there. A zero propagates and bounds all future
jumps. Otherwise the relation gives

$$c_i^2(e_{i+4}-e_{i+2})=c_{i+1}^2(e_{i+2}-e_i).$$

Unbounded upward jumps give at least one strict rise along a parity
class. The identity propagates that rise, giving $e_{j+2k}\ge e_j+k$.
Yet $|e_i|^3<Y_i$ on this tail implies by induction
$Y_i\le(K+i)^2$ in local coordinates for any integer $K\ge1$ with
$K^2\ge Y_0$. This contradicts linear jump growth.

The scaled orbit already has unbounded upward jumps. For the reduced
orbit, failure of the event on a tail would imply $2u_i\le3u_{i+1}$
there. [Stability](ModularReturn.lean) then forces cancellation to stop.
The [orbit alternative](Joint.lean) now gives unbounded upward jumps
for the reduced sequence itself. The decoder eventually agrees with
the true numerators, so a finite initial mismatch has no effect.

The inequality does not imply a positive density of events, nor does
it require a nonzero determinant at an index with a large jump.

## Rigidity on a single trajectory

[FlatMinor](FlatMinor.lean) removes a degeneracy. If $x,y,z$ start an
exact edge and $d=\gcd(x,y)$, then $d\mid z$. Consequently $xz=y^2$
would imply $(x/d)\mid(y/d)^2$ and hence $x/d=1$. The adjacent band
and unequal neighbors rule this out. Thus **every minor is nonzero**.

[FlatBlock](FlatBlock.lean) now needs only
$2^L>\max(|H_0|,|H_{L+1}|)$ for a block $D_0=\cdots=D_{L-1}=0$.
Condensation and coprimality force $H_{i+1}=rH_i$ for a fixed sign $r$.
If every adjacent gcd strictly increased, the divisibility chain would
force the final minor to have magnitude at least $2^{L+1}$. At a pair
of equal gcds, Bézout's identity makes the common coefficient
$(Y_{i+2}+rY_i)/Y_{i+1}$ integral. The band leaves only 2 for $r=1$
and 0 for $r=-1$. This proves the arithmetic or alternating conclusion
in Lean, including both ends of the block.

[EventRank](EventRank.lean) gives two further tests. With $a,b,c,f,g$
the initial height and its first through fourth forward differences,

$$D_i=(ac-b^2)g-af^2+2bcf-c^3.$$

Writing $T_i$ for the four by four determinant, condensation gives

$$D_i D_{i+2}-D_{i+1}^2=H_{i+2}T_i.$$

Thus a nonzero change on the left has magnitude at least $|H_{i+2}|$.
In particular, if all three determinants have magnitude at most $K$
and $|H_{i+2}|>2K^2$, the three determinants are geometric in the
cross-product sense. The inequality allows small minors or large
determinants, so it gives no unconditional density estimate.

More strongly, a constant determinant on an interval yields fixed
rational $a,b$ with

$$Y_{i+3}-Y_i=aY_{i+1}+bY_{i+2}.$$

[EventLimit](EventLimit.lean) proves that a whole such tail with
$Y_i\to\infty$ and adjacent ratio tending to one must be quadratic.
First divide by $Y_i$ to see $a+b=0$. Now
$Y_{i+2}+(1-b)Y_{i+1}+Y_i$ is constant. Dividing again gives $b=3$.
Hence $2Y_i=h i^2+B i+C$ for integers $h,B,C$ in local coordinates.
Direct substitution gives $D=-h^3$. For the scaled rational orbit the
[large jumps](HankelOrbit.lean) exclude $h=0$ and positivity excludes
$h<0$. The dyadic cover excludes $h=2^l$ at any shift. This conclusion
also applies to any convergent surviving seed by eventual proportionality
to the scaled orbit for the growth and ratio conditions, followed by
the seed's own integer recurrence for the cover.

The [quotient argument](QuotientProof.md), subject to independent review,
excludes every positive curvature on a scaled rational orbit. Thus the
determinant must change infinitely often. [The Lean implication](GenusReduction.lean)
takes exclusion of quadratic tails as a hypothesis. This still leaves
the spacing and cost of changes open.

[The follow-up](EventPower.md) treats alternating determinants and
small minors and gives a stronger growth conclusion under the same
quadratic-tail hypothesis. The finite controls below remain relevant.

## Why a fixed local charge fails (paper construction)

Consider any fixed number $k\ge3$ of edges, requiring $k+2$ heights.
One can have **every available determinant nonzero**, no cancellation,
and arbitrarily small input and relative height errors throughout.
The construction varies the starting state and the starting index.

Start rational offsets $c_0=0,c_1=1$. At stage $j=1,\ldots,k$ set
$x_i=c_i-c_j$ for $0\le i\le j$. Starting from $z_0=t x_0-x_1$, evaluate

$$z_{i+1}=z_i(z_i+x_{i+1})/x_i,\qquad i<j.$$

Each divisor is nonzero. As a polynomial in $t$, $z_j$ has degree
$2^j$ with negative leading coefficient since all $x_i$ for $i<j$
are negative. Set $c_{j+1}=c_j-z_j$. Choose a large positive integer
$t=t_j$ so the new jump is positive and differs from the preceding
one. Also require the newest determinant on offsets to be nonzero
whenever five entries are available. This is possible inductively
by keeping every three-entry minor on offsets nonzero. Its coefficient
of the newest entry is the first offset of that triple, positive
except in the initial triple whose minor is already $-1$. The new
determinant has the preceding nonzero minor as coefficient.

Clear all offset denominators by a common scale. Multiply the resulting
integer offsets again by the lcm of all their positive differences.
Call the final offsets $e_i$. For translations $N$ congruent to 1
modulo that lcm, $Y_i=N+e_i$ are pairwise coprime. Indeed any common
prime divides a difference and hence that lcm. Translation gives a
polynomial in $N$ for each determinant, nonzero at zero, so avoid
finitely many exceptions. Increasing $N$ makes all relative jumps small.

Choose $b_0\equiv t_j\pmod {Y_j}$ simultaneously for $1\le j\le k$.
Inductively $z_i=b_iY_i-Y_{i+1}$ and $z_{i+1}=b_i z_i$ determine
$b_{i+1}=(z_{i+1}+Y_{i+2})/Y_{i+1}$. Modulo $Y_j$, every earlier
height is invertible. Up to that position the rational specialization
above, scaled by the common offset multiplier, is exactly this
calculation. All denominators of the offsets and divisions must be
units here. To ensure this, include the original clearing factor in
the final lcm. Then $z_j=-Y_{j+1}\pmod {Y_j}$, proving integrality.
Coprimality gives $\gcd(Y_i,z_i)=1$ at every observed state.
Consequently all transitions of the reduced tail are clean.

For fixed offsets and $N$, take the first CRT solution at or above
$A_n=2^{2^n}$. As $n$ increases, $b_0/A_n\to1$ and the later normalized
inputs tend successively to $r_0=1$, $r_{i+1}=r_i^2Y_i/Y_{i+1}$.
With $k$ fixed, all those limits tend to 1 as $N$ grows. Choose the
translation first, then $n$ large enough also for $Y_0,Y_1\le2^n$.
This proves the claim without any infinite extension or fixed prefix.

The Bellman comparison in [Kovač and Tang](https://arxiv.org/abs/2607.28387)
suggests tracking the normalized state $w_i=z_i/(A_{n+i}Y_i)$.
Its exact transition is $w_{i+1}=w_i(b_i/A_{n+i})Y_i/Y_{i+1}$.
The controls disprove any uniform positive per-event lower bound on
the sum of log cancellation, absolute normalized input errors and
absolute log height ratios on a fixed window. They also defeat a
bounded continuous potential of these normalized states with a fixed
positive charge, since both endpoints can approach the same state.
A potential sensitive to the inherited denominator, a growing window
or a charge vanishing with height is still possible.

## Replay and limits of the sample

[The controls](event_control.py) use direct integer arithmetic for three,
four and five edges, requiring normalized input errors below $2^{-10}$.
These executable examples use smaller starting indices to keep $A_n$
representable. They test the transitions and both bands, and omit the
initial height cap. The preceding existence proof explains how to
meet the cap by increasing the start.

For the full starts 4 and 5, count maximal continuations reaching
depths 3 and 5 respectively, weighted by initial scale. Count every
nonzero determinant on each such continuation. A shared prefix is
counted once per initial triple. This differs from counting all shorter
endpoints, since earlier failures do not reach the split.

| Start | Nonzero events | All three row gcds equal | Largest absolute determinant divided by row product |
|---:|---:|---:|---:|
| 4 | 174 | 174 | 64 |
| 5 | 1,075,074 | 1,065,295 | 2,259 |

For start 5 the counts at distances 1 through 6 between successive
events were 348,284, 2,557, 1,142, 25, 3 and 3. These finite counts
give no bound on gaps for arbitrary starts.

For the targeted sample take $2^{n-1}\le x\le2^n$, coprime
$y\le2^n$ at distance 1 through 3 in the band, and $|b-A_n|\le32$.
Follow each to failure or depth 10. Every sampled triple failed.

| Start | Triples | Reached depth 3 | Nonzero first determinant | Deepest |
|---:|---:|---:|---:|---:|
| 6 | 8,970 | 21 | 16 | 4 |
| 7 | 18,070 | 56 | 56 | 7 |
| 8 | 36,010 | 220 | 211 | 5 |

The larger starts are samples only. The [bounded-visits work upstream](https://github.com/lefttosolve2/open-math-agents/pull/316094)
does not rule out these local patterns on the divergent normalized
LCM branch. The next question is how often a fixed earlier denominator
allows a large event. The [overlap bound](SkipWindows.md) only accumulates
certified losses. The construction above prevents assigning a loss
to every nonzero event independently of the earlier denominator.
