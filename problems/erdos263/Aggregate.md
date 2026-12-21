# Erdős 263(i) — how much of a denominator survives?

Assume the original limit $2^{2^i}/b_i\to1$ and suppose the reciprocal
sum is rational. Use the [joint reduced orbit](Joint.lean) with
$u_i/v_i$ the tail in lowest terms, $b_i u_i=v_i+g_i u_{i+1}$ and
$b_i v_i=g_i v_{i+1}$. Write $\rho_i=g_i u_{i+1}/u_i\to1$.

## A long interval with one common divisor

For $m\le n$ put
$$
 H_n=\gcd(v_m,\ldots,v_n),\quad D_n=v_m/H_n,\quad
 E_n=\gcd\left(v_m,\prod_{j=m}^n u_j\right).
$$

For each fixed pair of natural numbers $K,k$, every sufficiently late
$m$ and **every** $m\le n\le m+K2^m$ satisfy
$$
 H_n^{k+1}>v_m^k,\qquad E_n^{k+1}<v_m.
$$
This [survival theorem](Horizon.lean) requires neither a jump cap nor
a future minimum. The common divisor can vary with the window. It
measures size on a logarithmic scale, not a proportion of the primes.

[Aggregate.lean](Aggregate.lean) proves the stronger finite identities
behind this bound. Put $s_i=\gcd(H_i,b_i)$. Then
$$
 E_n\mid D_n,\qquad D_n\mid\prod_{i=m}^{n-1}s_i,\qquad
 D_n\prod_{i=m}^{n-1}s_i\mid\prod_{i=m}^{n-1}g_i.
$$
Indeed, let $d=H_i/H_{i+1}$ and $t=v_{i+1}/H_{i+1}$. These are
coprime. The denominator update gives $b_i d\mid g_i t$, hence
$d\mid g_i$. The numerator update and coprimality give $d\mid b_i$.
Also $s_i$ divides both $g_i u_{i+1}$ and $g_i v_{i+1}$, so it
divides $g_i$. Divide $b_i d\mid g_i t$ by $s_i$ before cancelling
$t$ against $d$. This proves $d s_i\mid g_i$. Multiply over steps.
Finally $H_n$ is coprime to every numerator in the interval.
A factor lost and subsequently reacquired remains charged.

Consequently $D_n^2$ divides the cancellation product. By
[Finance263.square](Finance.lean), at late starts $D_n^3$ divides the
joint cost product. At a low of $u$ the square is at most
$\prod_{i=m}^{n-1}\rho_i$, hence at most $R^{n-m}$ for every fixed
$R>1$ sufficiently late. For arbitrary starts use
$X_j=u_j\prod_{i<j}g_i$. Its successive ratios tend to one. For each
fixed $a$, eventually $D_n^a\le X_{n+1}^a<2^n$ uniformly in $m\le n$.
Take $a=(k+1)(K+1)$ and use $n\le(K+1)2^m$ and $v_m\ge2^{2^m}$.

## Two sufficient conditions stated entirely in the inputs

**Near multiples.** [InputGap263.irrational](InputGap.lean) proves
irrationality if for some fixed positive integer $k$ there are arbitrarily
late $j$ admitting a divisor $M$ of $\prod_{i<j}b_i$ and an integer
$r\ge0$ such that
$$
 b_j\equiv\pm r\pmod M,\qquad (r+2)^k 2^j\le M^k.
$$
For instance, take any earlier term $M=b_{j-1}$ and bounded $r$
at infinitely many positions. The limit gives the inequality for
$k=1$ eventually. The earlier index and divisor can also vary.

Indeed $b_j X_j\equiv X_{j+1}\pmod M$ from the denominator recurrence.
Eventually $0<X_{j+1}<2X_j$, $X_{j+1}\ne X_j$ and $X_j^k<2^j$.
A positive residue with $(r+2)X_j<M$ would force
$X_{j+1}=rX_j$, impossible. A negative residue would force
$M\mid X_{j+1}+rX_j$ with that sum strictly between zero and $M$.
More generally $a b_j\equiv c\pmod M$ recovers the exact ratio
$a X_{j+1}=c X_j$ whenever both products are smaller than $M$.

**Positive Sylvester gaps.** Let $F_i=b_i^2-b_i+1-b_{i+1}$ and
$W_i=\operatorname{lcm}_{j<i}(b_j)/b_i$. Fix $K\ge1$ and retain
only $i$ with $W_i<W_j$ for every $j>i$ and $W_{i+1}-W_i>K$.
[SignedExits263.irrational](SignedExits.lean) proves irrationality
if the sum of $\max(0,F_i)/b_{i+1}$ on those indices converges.
Indeed, there the relative jump is at most
$$
 b_i^2/b_{i+1}-1\le \max(0,F_i)/b_{i+1}+2/b_i
$$
eventually. Apply the [last-exit mass theorem](Mass.md).
Thus, even on the oscillating branch, these positive gaps alone
must supply divergent mass in a counterexample.

For the exact signed dynamics put $r_i=g_i u_{i+1}-u_i$.
[SignedDivision.lean](SignedDivision.lean) shows $a_i=b_i^2/g_i$
is integral and coprime to $u_{i+1}$, with
$$
 a_i r_i=F_i u_{i+1}+r_{i+1},\qquad
 \left\lfloor a_i r_i/u_{i+1}\right\rfloor
 = F_i-\mathbf{1}_{r_{i+1}<0}
$$
where the floor formula holds eventually. This correction matters
when transferring the [positive recurrence for 243](Loss.md).

## Three-unit cap and the missing step

[ManyPrimes263.many](ManyPrimes.lean) assumes $u_{i+1}\le u_i+3$
eventually. For every fixed natural $B$ and positive integer $k$,
at every late $m$ there is a set $S$ of size greater than
$(1-1/k)m$. All its primes exceed $m+B^m$. They divide every
$v_j$ through $m+B^m$ from $m$ and divide no input on the half-open
interval. The proof discards small primes and applies
[spacing](Crowding.lean) to show that too many remaining primes below
the threshold would force a geometric progression past it. Every
earlier cancellation is smaller than the endpoint. This strengthens
[one-prime survival](SlowLoss.lean) and removes the low requirement.
The fixed base $B$ is chosen before the starting threshold.

A fixed number of clean steps cannot force an encounter from the
local identities alone. For any prime $p>3$ choose $u_0=p-1$ or
$p-2$ coprime to three. Put $u_i=u_0+3i$ through $L\le p-2$.
These heights avoid $p$. Choose $v_0$ arbitrarily large, divisible by
$p$ and congruent to $-3$ modulo the product of the heights.
With $b_i=1+(v_i+3)/u_i$ and $v_{i+1}=b_i v_i$, the identity
$v_{i+1}+3=(v_i+3)(u_i+v_i)/u_i$ preserves divisibility by the
remaining product. All fractions are reduced and the first rise skips
$p$. [Exact tests](test_aggregate.py) exercise this construction.
No dyadic asymptotic or infinite extension is asserted.

**Open obligation.** Force some fixed $k,K$ and arbitrarily late
starts $m$ with $E_n^{k+1}\ge v_m$ by $n\le m+K2^m$, or contradict
one of the two input constraints above. Support size alone provides
no such encounter. The three-unit case itself remains open here.

The comparison uses [Cook, Section 7](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf#page=27)
on one-step valuations and the [upstream centered split](https://github.com/lefttosolve2/open-math-agents/blob/b3c1129d879bc3df54ffe6f20f778166f92d7819/reductions/Erdos263.erdos_263.parts.i.R1.H2.R1.lean).
The December 21 refresh of [263](https://github.com/lefttosolve2/open-math-agents/pull/316094)
and [243](https://github.com/lefttosolve2/open-math-agents/pull/312562)
did not identify a proof of the missing implication. No priority claim
is made. See [verification commands](Mass.md).
