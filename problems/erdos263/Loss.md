# Erdős 263(i) — prime loss and the signed Sylvester gap

The unrestricted question remains open. The strongest unconditional
restriction here on a putative rational orbit is a **peak before loss**
bound uniform in the prime and exponent. It gives a concrete test for
any proposed construction of long constant blocks.

Use the [joint orbit](Joint.lean) supplied by rationality and the original
asymptotic hypothesis. Its reduced tail is $u_i/v_i$, with $u_i$ tending
to infinity. The cancellation $g_i$ satisfies

$$
 b_i u_i=v_i+g_i u_{i+1},\qquad b_i v_i=g_i v_{i+1},
 \qquad \rho_i=g_i u_{i+1}/u_i\longrightarrow1.
$$

Call $m$ a low if $u_j\ge u_m$ for all $j\ge m$. Write
$M_J(i)=(u_{i+1}-u_i)/u_i$ when $u_{i+1}>u_i+J$ and zero otherwise.

## Which estimates allow the prime to move?

* [Peak and adaptive block](ClearanceCost.lean). Take any sufficiently
  late low $m$. If $p^k\mid v_m$ and $p^k\nmid v_n$ for $n\ge m$,
  some $m\le i<n$ satisfies $5u_i>4p^{k+1}u_m$. Indeed, at the
  [first loss](PrimeCollapse.lean), $p^k\mid b_i$ and $p^{k+1}\mid g_i$.
  Use $\rho_i<5/4$ and the low property. The same peak is necessary
  if $[m,n)$ contains a block of $R+1$ equal positive rises at most
  $J$ with $g=1$, where $J<p<R$ and $k\ge1$. The block hits a
  multiple of $p$ in $u$, forcing loss by coprimality. The threshold
  is independent of $J,R,p,k$. No summability is used.
* [Finite windows](ClearanceCost.lean). Fix $J\le624$ and a prime
  $p>J$. Some $C$ works for all sufficiently late starts $m$, all
  $k\ge1$ with $p^k\mid v_m$ and all $n\ge m$ with $5u_n>6u_m$.
  Either a loss in $[m,n)$ satisfies $2p^{k+1}u_{i+1}<3u_m$, or
  $\sum_{[m,n)}M_J>1/(40(C+1))$. In the latter case disjoint windows
  charge their costs separately by `packing`. To see the alternative,
  apply [local accounting](LocalBlocks.lean) to every prefix on which
  the power persists. A long constant block there would force a hit
  modulo $p$. With small total cost, all such prefixes stay below or
  at $6u_m/5$, so the first loss occurs before the gain and the rate
  bound gives the drop. Both $C$ and the starting threshold may
  depend on $p$.
* [Summable case](PrimeCollapse.lean). If $\sum M_J<\infty$ for
  $J\le624$, the drop is forced for each fixed $p>J$ uniformly in
  the exponent. At late lows neither $v_m$ nor $b_m$ contains any
  prime from a prescribed finite set above $J$. A new prime in $b_m$
  would enter $v_{m+1}$ too close to the low to allow the drop. Yet
  arbitrarily late cancellations contain arbitrarily large prime
  squares by [active support](Support.lean) and [recurrence](Clearance.lean).
  For any fixed $J$ with summable mass, after a late $g_i\ge4$,
  recovery to $u_n\ge u_i$ at $n\ge i+1$ costs
  $16J(n-i-1)>3u_i$ by [positive variation](ClearanceCost.lean).
* [Slow loss](SlowLoss.lean). Under the eventual cap $u_{i+1}\le u_i+3$,
  fix any natural $B$. At every sufficiently late low $m$ some prime
  $p>3$ with $p\ge B^m$ divides **every** $v_n$ for $m\le n\le m+B^m$.
  At least $m/2$ distinct active primes are at least $m/8$ and exceed
  $v_0$. Each comes from an earlier input. [Spacing](Crowding.lean)
  separates them by a factor $(B+1)^2$, so the largest is at least
  $B^m$. Losing it would cost $u_m p^2\le6(n-m)$ by
  [repayment](Repayment.lean), impossible on this interval.
  The prime can change with $m$ and $B$. Recurrence gives no upper
  bound on the waiting time.

## What transfers from upstream?

The [centered split for 263](https://github.com/lefttosolve2/open-math-agents/blob/b3c1129d879bc3df54ffe6f20f778166f92d7819/reductions/Erdos263.erdos_263.parts.i.R1.H2.R1.lean)
uses $\delta_i=\rho_i-1=b_i-1-v_i/u_i$.
Set $D_i=b_i^2-b_i+1-b_{i+1}$ and $r_i=g_i u_{i+1}-u_i$.
[SylvesterBridge.lean](SylvesterBridge.lean) proves

$$
 \rho_i(D_i+\delta_{i+1})=b_i^2\delta_i,\qquad
 b_i^2 r_i=D_i(u_i+r_i)+g_i r_{i+1}.
$$

Eventually $b_i\ge8$ by the original limit. The recurrence then gives
$2u_i<b_i^2$ eventually. Coprimality and $u_i>1$ force $|r_i|\ge1$.
Thus $D_i$ and $\delta_i$ eventually have the same strict sign.
Lows supply arbitrarily late positive signs. The possibilities are
eventual positivity or infinitely many of each sign. In particular
the eventual $D_i\le0$ premise of the [243 telescope](https://github.com/lefttosolve2/open-math-agents/pull/312562)
fails for such an orbit.

On the positive branch the following paper identification applies to the
[primitive reduction for 243](https://github.com/lefttosolve2/open-math-agents/blob/b3c1129d879bc3df54ffe6f20f778166f92d7819/reductions/Erdos243.erdos_243.R1.H2.R1.H1.R1.H1.R1.lean).
Use its $(a,c,b)=(b_i,u_i,r_i)$ after shifting past the threshold.
Since $0<\delta_{i+1}<1$, the integer quotient is $D_i$ and the
remainder is $g_i r_{i+1}$. Coprimality of $u_{i+1},r_{i+1}$ makes
the gcd exactly $g_i$. Summable mass through cap 624 rules out
eventually cancellation-free dynamics. The infinitely cancelling
branch still needs an exclusion. Negative next discrepancies also
require signed remainders. The upstream [bounded-visits proof](https://github.com/lefttosolve2/open-math-agents/pull/316094)
does not supply this exclusion. The comparison complements the
[centered expansion literature](https://math.colgate.edu/~integers/aa28/aa28.pdf).

## Overlap check and remaining target

Run the [triple generator](Cycles.md) with
`/tmp/triples 1000 | python3 shapes.py 1000`. In six recurrent
components, 75 primitive quadruples have no integer ancestor. Three
have two distinct dead discriminants, 17 have three with one negative,
and 55 have three with two negative. In every three-discriminant case
the product is nonsquare, excluding the only possible odd relation
beyond a singleton. The script also checks an explicit prime witness
by direct evaluation in each case.

The seven remaining occurrences have primitive rise shapes
$(1,1,9,441)$ once, $(9,9,81,1)$ three times and $(81,81,81,1)$ three
times. Normalize each triple overlap by its gcd. Only a constant
quadruple can precede the last shape, and no changing shape has a
successor among these shapes or constants. This obstruction survives
arbitrary rescaling. Completeness of the shape list is limited to
the enumerated root range.

The next target is to force an early hit modulo an **active** prime
before the peak bound allows its loss. A fixed-length block theorem
alone gives no guarantee that its length exceeds a moving prime.
An alternative is to bound the waiting time for loss in terms of
the starting index, which would confront the slow-loss theorem in
the three-unit case. See [replay instructions](Mass.md).
