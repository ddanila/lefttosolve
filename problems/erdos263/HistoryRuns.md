# What earlier inputs force on later runs

Assume positive integer inputs with $A_i/b_i\to1$, where $A_i=2^{2^i}$.
If the sum is rational, write the reduced tails as $u_i/v_i$ and put

$$
P_m=\prod_{i<m} b_i,\quad G_m=\prod_{i<m}g_i,\quad q=v_0.
$$

Here $b_i u_i=v_i+g_i u_{i+1}$ and $b_i v_i=g_i v_{i+1}$.
For fixed integers $K,k\ge1$, **every sufficiently late run of steps
from 1 through K starting at m has length $L$ with $L^k<2^m$**.
The threshold is uniform over endpoints, with no restriction on steps
outside the run. [HistoryDecode](HistoryDecode.lean) gives an input-only
irrationality criterion. Apply [signed reconstruction](GapDecode.md)
to each adjacent pair to get the heights. Infinitely many violations
for one fixed pair of exponents suffice.

## Paying for the primes

Take the gcd $H$ of all denominators from $m$ through $n$, put
$F=v_m/H$ and $D=G_m F$. By [HistoryPrimes](HistoryPrimes.lean)
and [HistoryRuns](HistoryRuns.lean),

$$D H=G_m v_m=qP_m,\qquad D^2\mid G_m G_n.$$

The square uses [the aggregate loss lemma](Aggregate.lean), so it
counts a factor even if it disappears and later returns. For $i<j<m$,
$\gcd(b_i,b_j)\mid G_m$. Indeed $b_i\mid G_j v_j$ and
$\gcd(v_j,b_j)\mid g_j$. Thus if $b_i>D$, some prime power dividing
$b_i$ fails to divide $D$. Its prime divides $H$, and two distinct
earlier inputs cannot supply the same prime this way. This argument
allows repeated factors of arbitrary multiplicity.

Choose $N$ so $A_i<2b_i\le4A_i$ thereafter. For
$B\ge\max(A_N,2D)$ with $B^{2^K}<A_m$, take the first $r$ with
$A_r>B$. Then $r+K\le m$ and the next $K$ inputs starting at $r$
are above $D$ and at most $B^{2^{K+1}}$. Their distinct primes
$p_0,\ldots,p_{K-1}$ have product $R\le B^{a(K)}$,
where $a(K)=K2^{K+1}$.

## Counting jumps and losses

[HistoryWindow](HistoryWindow.lean) chooses $t$ in $[u_m,u_m+R)$
with $p_i\mid t+i$ by the Chinese remainder theorem. Every height in
the window is coprime to $H$, so the $K$ consecutive heights starting
at $t$ are forbidden, as are their translates by multiples of $R$.
For each step shift the forbidden interval forward by $R$ times
$\max(0,u_{j+1}-u_j-K)$. Induction keeps the height below the shifted
interval even after drops. With $E$ the sum of those excesses,

$$u_n-u_m < R(1+E)\le B^{a(K)}(1+E).$$

For fixed $K,k$ and all sufficiently late starts, if $E=0$ then
either the positive part of the net gain raised to $k$ is below $2^m$
or $F^{2(2^K+k a(K))}\ge2^m$. To see this take $C=A_N+2$ and
$B=CD$. Every fixed power of $C G_m$ is eventually below $2^m$
by [Horizon](Horizon.lean). If the loss alternative fails, bounding
the product by the square of its larger factor gives
$B^{2^K+k a(K)}<2^m$, enough for both the space condition and the gain.

On strictly increasing late runs $g_j=1$ by the tail ratio, so $F=1$.
This gives $L\le(C G_m)^{a(K)}$ for fixed $K$. There is also a single
threshold valid **simultaneously for all $K\ge1$** with

$$L\le K+(C G_m)^{a(K)}.$$

Skip the first $K$ steps if available. The cost stays constant and
$A_{m+K}=A_m^{2^K}$ supplies the space. The estimate is useful for
varying $K$ when $a(K)\log(C G_m)=o(m)$. For instance polynomial
$G_m$ allows $K\le(1-\epsilon)\log_2 m$ for fixed $0<\epsilon<1$.

The decoded denominator eventually equals $v_m$. Then
$T_m=P_m/\gcd(P_m,v_m)$ satisfies $T_m\mid G_m\mid qT_m$.
This replaces $G_m$ by the observable $T_m$ in the fixed-$K$ bound
after absorbing $q$ into the constant.

## Unit steps

[UnitHistory](UnitHistory.lean) shows that a crossing at upward speed
at most one excludes every prime at most the net gain from $H$.
Thus any earlier prefix whose inputs are at most that gain has its
entire product dividing $D$. For a late unit run take the first $r$
with $b_r>L$, which exists by $L<2^m<b_m$. Then $P_r\mid G_m$.
As $L$ grows, $r$ tends to infinity and $P_r/b_r\to\infty$ by
$G_r v_r=qP_r$, $v_r/b_r\sim u_r$ and escape of the heights.
Consequently for every constant $c$, all sufficiently long and late
unit runs satisfy $cL<G_m$.

## The long grid and its history

The [clean grid](GapDecode.md) with $U=N$ and
$L=\lfloor 2^N/(4N)\rfloor$ passes the local signed tests. Even if
we keep only $L$ inputs, they decode $L-1$ heights and $L-2$ unit
increments. Eventually $(L-2)^2\ge 2^N$. Hence these blocks cannot
recur infinitely often in one rational sequence, regardless of how
the joins are chosen. This application uses the grid estimates on
paper and the Lean criterion with $K=1,k=2$.

For a finite control, attach the dyadic prefix $b_i=A_i$ for $i<N$
to a grid with odd entering denominator. Then $P_N$ is a power of
two, so $P_N\mid G_N$. In fact $P_N=A_N/2$. Restarting at the
grid would set the recorded cost to one and erase that history.
The tests compare both descriptions for 3, 5 and 8 steps. The
resulting rational totals depend on the chosen grid.

## Finite replay

Run [prime_history.py](prime_history.py) with the [regression suite](Mass.md).
For each earlier input the replay uses the whole residual divisor
$b_i/\gcd(b_i,D)$. These divisors are pairwise coprime and divide $H$
by the same prime-power argument. For each feasible $K$ the replay
takes the $K$ smallest nontrivial divisors and checks the moving
bound at every step. Counts of checks can therefore exceed counts
of intervals with witnesses.

| Seed replay through denominator 256 | Count |
| --- | ---: |
| Windows at offset zero | 13,296 |
| Windows restarted at offsets 1 through 4 | 18,626 |
| Nonempty intervals in these 31,922 windows | 109,691 |
| Intervals with loss | 19,777 |
| Intervals where the endpoint gcd exceeds the common gcd | 3,332 |
| CRT checks | 48,393 |
| Checks with positive excess | 11,866 |
| Checks with zero excess | 36,527 |
| Zero-excess checks with strictly positive steps | 1,040 |

Six alternative scales each gave one extra single-step interval
without earlier inputs. The table excludes those controls. Each
restart accounts only for history from its seed onward. These finite
counts give no asymptotic frequency estimate.

## What remains open

For an interval ending by $2m$, the loss term obeys $F^2\mid G_{2m}$
and so is subexponential in $m$. That still allows enough cancellation
to interrupt every long run. A second possibility is that the jump
cap grows too fast. For example, the scalar data $u_m=(m+1)^2$,
$g_m=1$ have coprime consecutive heights, escape and ratio tending
to one. Every jump eventually exceeds any fixed $K$. Even the
simultaneous bound allows such runs since their final jump is $2n+1$.
These data supply no denominators or inputs and give no rational
counterexample. A further argument must exploit the compatibility of
the actual reduced tails across jumps or losses.
