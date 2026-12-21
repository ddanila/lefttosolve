# Erdős 263(i) — consecutive input constraints and residue traces

The unrestricted question remains open. This round uses the
[persistent divisor](Aggregate.md) to compare consecutive inputs and
to distinguish possible starting values. All claims about rational
counterexamples assume $b_i>0$ and $A_i/b_i\to1$ for $A_i=2^{2^i}$.

## An input-only polynomial obstruction

Let $P_i=\prod_{j<i} b_j$. Fix a degree $d$ and positive integer $k$.
Suppose that at arbitrarily late indices $i$ there are a positive
divisor $M$ of $P_i$ and an integer polynomial $F$ of degree at most $d$
such that
$$
 b_{i+1}\equiv F(b_i)\pmod M,\qquad
 (1+\|F\|_1)^k 2^i\le M^k.
$$
Here $\|F\|_1$ is the sum of absolute coefficients. Then the reciprocal
sum is irrational by [PolynomialGap263.irrational](PolynomialGap.lean).
Both the coefficients and the divisor may change on every visit.
The Lean statement encodes $F=f-q$ using nonnegative coefficients.
Splitting by sign realizes exactly the stated norm.

In particular, for a rational sum and each fixed $F$ the gcd of
$P_i$ and $b_{i+1}-F(b_i)$ is $2^{o(i)}$. This includes squaring and
the Sylvester polynomial. With $F(x)=(x-r)^2+s$ one gets a test on
consecutive offsets. If $b_i-A_i\equiv r$ and
$b_{i+1}-A_{i+1}\equiv s$ modulo $M$, it suffices to have
$$
 ((1+|r|)^2+1+|s|)^k2^i\le M^k
$$
at arbitrarily late visits. [DyadicGap263.irrational](DyadicGap.lean)
uses $A_{i+1}=A_i^2$ exactly. No inverse of two is used.

### Why cancellation cannot invalidate the test

Write $G_i=\prod_{j<i}g_j$, $X_i=G_i u_i$ for the unreduced observation
from the [joint orbit](Joint.lean). Set $T=\max(X_i,X_{i+1},X_{i+2})$.
Take $H=\gcd(M,v_i,v_{i+1})$. Since $G_jv_j=v_0P_j$, we have
$M\mid G_{i+1}H$. In particular the entire transfer cost is at most $T$.

Modulo $H$ we have $b_i x\equiv y$ and $b_{i+1}w\equiv z$ with
$(x,y,w,z)=(u_i,g_i u_{i+1},u_{i+1},g_{i+1}u_{i+2})$. These four
integers are at most $T$. Homogenize $f,q$ to degree $d$, writing
$f^*(x,y)=\sum_j f_j y^j x^{d-j}$. Then
$$
 zx^d+wq^*(x,y)\equiv wf^*(x,y)\pmod H.
$$
Equality would give $w\mid zx^d$. But $w$ is coprime to both $z$
and $x$, and eventually $w>1$. Consequently
$H\le(1+\|F\|_1)T^{d+1}$ and $M\le(1+\|F\|_1)T^{d+2}$.
For fixed $d,k$, eventually $T^{(d+2)k}<2^i$.

## Reconstruction over one window

Fix $K$. For every sufficiently late $m$ and $m\le L\le K2^m$ put
$H=\gcd(v_m,\ldots,v_{m+L})$. The following properties hold
simultaneously.

* At every consecutive pair in this window, any signed representatives
  $r,s$ of the two offsets modulo $H$ satisfy
  $H<((1+|r|)^2+1+|s|)^2$. Indeed $T^6<H$ uniformly on the window.
* The congruences $b_i X_i\equiv X_{i+1}\pmod H$ recover the ratios.
  Any two traces with the same residues and all observation squares
  below $H$ have equal cross products, since both products are
  strictly below $H$. This argument works even for nonunits.
* Among traces obeying the bounds and consecutive equations of
  [TraceRigidity263.Trace](TraceRigidity.lean), at most one
  input window occurs for any fixed residue sequence modulo $H$.
  Indeed, equality of ratios lets both candidates use the same
  observations in the [expansion bound](Expansion.lean). Distinct
  starts differ by at least $H$, while $(3/2)^L H>A_m/4$ by
  [the loss bound](Horizon.lean). The actual orbit supplies such a
  trace. Once the first input agrees, the recurrence forces equality at
  each following index. The ratio argument leaves open the absolute
  normalization of the observations.

These statements restrict the residue sequence. They do not prove
that every possible sequence violates a restriction.

## The three-unit cap

[CleanSpan.lean](CleanSpan.lean) treats the eventual cap
$u_{i+1}\le u_i+3$. For fixed $0<t<1$ and any late future minimum
$m$ of $u$, we have $g_i=1$ whenever $i\ge m$ and $3(i-m)\le t u_m$.
In fact $u_i\le(1+t)u_m$ and $\rho_i<2/(1+t)$, whereas $g_i\ge2$
would force $g_i u_{i+1}\ge2u_m$. Positive centered discrepancy
throughout this interval gives strict increase. The oscillating
branch can have downward steps even when $g_i=1$.

At any starting point with $p\mid v_m$ a clean progression by a
fixed $d$ prime to $p$ has at most $p-2$ steps. Otherwise the first
$p$ heights include a multiple of $p$ while the prime persists.
The limit is sharp for finite segments. For $p\ge5$ prime take
$u_0=p+3$, rise three and $p-2$ steps. Heights end at $4p-3$ and
skip both $2p$ and $3p$. The construction in [Aggregate.md](Aggregate.md)
works with these heights because they are coprime to three and avoid
$p$. Thus two crossings alone cannot give a contradiction.

## Finite search and replay

Run `python3 traces.py` from this directory. The census takes all
$7A_m/8\le b_m\le9A_m/8$ and initial observations between one and
$2^m$ inclusive, with the [frontier](Frontier.lean) ratio and
non-equality conditions. Given $(b,x,y)$, the next observation must
be $-b^2x$ modulo $y$. Its allowed interval has width $y/4$, so
there is at most one continuation. Test the resulting next input
against the next dyadic band and repeat. These are exact integer
computations independent of the Lean proof.

| Start | Seeds | 1 step | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 65 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 4 | 294930 | 36519 | 4683 | 715 | 92 | 29 | 3 | 1 | 0 |

At index four the unique seven-step survivor begins at 72139.
The start of the asymptotic band is unknown. A finite list of
excluded starts cannot resolve [Seed263.target](Seed.lean). An
eventually Sylvester continuation would have $F(x)=x^2-x+1$ and
zero polynomial defect at every late step. The polynomial criterion
would give irrationality by taking $M=b_{i-1}$, contradicting
[Seed263.rational](Seed.lean) for a surviving path with the original
limit. There is no proof that surviving paths must stabilize this way.

The [test suite](test_traces.py) checks direct enumeration of the
one-step relation, the size restriction on reconstruction, both signs
of the offsets, polynomial bounds, and the two-crossing controls.
See [replay commands](Mass.md).

## Remaining obligation and comparisons

It would suffice to force a polynomial congruence with the stated
size advantage at arbitrarily late positions. The limit controls
offsets relative to $A_i$, while the test concerns their residues
modulo a divisor of a preceding product. No implication between those
conditions has been proved here.

The comparison used [vector rational reconstruction](https://cs.uwaterloo.ca/~astorjoh/vecrecon.pdf),
[Cook's reciprocal-tail work](https://wcook04.github.io/practical-formal-verification/maths/problems/erdos_243.html)
and the [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/263.lean).
The December 21 upstream refresh found no unconditional closure in
the [bounded-visits work](https://github.com/lefttosolve2/open-math-agents/pull/316094)
or [243 telescoping argument](https://github.com/lefttosolve2/open-math-agents/pull/312562).
No novelty claim is made.
