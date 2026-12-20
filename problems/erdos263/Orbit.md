# Erdős 263(i) — integer approximations to the tails

Let $a_n=2^{2^n}$, let $b_n$ be positive integers, and suppose $a_n/b_n\to1$.
Write $P_n=\prod_{i<n}b_i$, $L_n=\operatorname{lcm}_{i<n} b_i$,
$Z_n=P_n/b_n$ and $T_n=\sum_{i\ge n}1/b_i$.
The unrestricted irrationality of $T_0$ remains open here.

## A finite arithmetic test at every late index

[Compatibility263.criterion](Compatibility.lean) gives an equivalence under just
these hypotheses. The sum is rational if and only if there are **one fixed**
positive integer $q$, integers $J_n$ and a constant $0<c<1$ such that eventually

$$
 |qP_n(b_{n+1}+b_n)-b_nb_{n+1}J_n|\le c b_{n+1}.
$$

Each comparison only needs the prefix through $n+1$. The Lean statement divides
both sides by $b_{n+1}$. Write $E_n$ for the signed expression inside the
absolute value after division. Set $D_n=qP_n$, $U_n=D_nT_n$ and
$R_n=D_nT_{n+1}$. By [Orbit263.remainder](Orbit.lean), $R_n\to0$.
Indeed $a_nT_n\to1$ and the ratio $R_{n+1}/R_n$ tends to zero.
Then

$$
 b_nU_n=D_n+U_{n+1},\qquad b_n(U_n-J_n)=E_n+R_{n+1}.
$$

If $T_0$ is rational take its denominator for $q$. Every $U_n$ is integral
by subtracting the finite prefix, so $J_n=U_n$ works even with $c=1/2$.
Conversely, put $e_n=U_n-J_n$. Eventually $|b_ne_n|\le(1+c)/2$, hence
$e_n\to0$. The integer $b_ne_n-e_{n+1}=D_n+J_{n+1}-b_nJ_n$ then has
absolute value less than one. Thus $|e_n|$ is eventually nondecreasing
and tends to zero, forcing equality to zero. One rational tail suffices.

The remaining task is to force violations for every fixed $q$ and $0<c<1$
arbitrarily far out, even with the best choice of $J_n$. Equivalently, the
least absolute residue of $qP_n(b_{n+1}+b_n)$ modulo $b_nb_{n+1}$, divided
by $b_{n+1}$, must have upper limit at least one (possibly infinite).
Testing any finite number of windows cannot establish this.

## Smooth input denominators

[Rate263.smooth](Rate.lean) proves irrationality for **every positive integer**
$k$ assuming only positivity and

$$
 b_n/a_n=1+k/n+o(n^{-k-1}).
$$

This includes every bounded rounding error in $b_n$ relative to
$a_n(1+k/n)$ for $n>0$. The limit assumption follows automatically.
For example $k=3$ allows the leading excess $3/n$ with an arbitrary
$o(n^{-4})$ residual.

Here is the proof. If the sum were rational, choose $q$ its reduced
denominator and let $X_n=U_n$. [Orbit263.representation](Orbit.lean)
gives positive integers with unbounded upward jumps and

$$
 X_n=qZ_n+R_n,\qquad
 b_n^2 X_n+X_{n+2}=(b_n+b_{n+1})X_{n+1}.
$$

The second identity follows by eliminating $D_n$ from two successive
steps. For the jumps write $T_n=u_n/v_n$ in lowest terms, with
$g_nu_{n+1}=b_nu_n-v_n$ and $g_nv_{n+1}=b_nv_n$.
Then $G_n=\prod_{i<n}g_i$ satisfies $X_n=G_nu_n$.
The [reduced dichotomy](Reduced.md) gives arbitrarily large upward
jumps in $u$ or arbitrarily large cancellation factors. In the latter
case $G$ grows without bound and every later strict rise of $u$ gives
a jump of at least $G_n$ in $X$. Such rises occur arbitrarily late.

For $n>0$ put $S_n=n(n+1)\cdots(n+k-1)$,
$W_n=P_n/(a_n S_n)$ and $\delta_n=b_n/a_n-1-k/n$. Direct substitution gives

$$
 |W_{n+1}-W_n|=\frac{|n S_n\delta_n|}{k}
 W_n(1/S_n-1/S_{n+1}).
$$

The first factor tends to zero. Once it stays below $C>0$ and $S_n\ge4C$,
induction bounds $W_j\le2W_n$ for $j\ge n$ by summing to get
$|W_j-W_n|\le 2CW_n(1/S_n-1/S_j)$. First take $C=1$ to get boundedness
above and away from zero and the Cauchy property. Then let $j\to\infty$
for arbitrary $C$ to obtain $W_n=\lambda+o(1/S_n)$ with $\lambda>0$.
Consequently

$$
 Z_n=\lambda Q(n)/(n+k)+o(1),\qquad Q(t)=t\prod_{i=0}^{k-1}(t+i).
$$

Let $H(t)=(Q(t)-Q(-k))/(t+k)$, an integer polynomial. Thus
$X_n=q\lambda H(n)+o(1)$. Applying $k+1$ forward differences gives
integers tending to zero. They eventually vanish. Descending one
difference at a time, each error is eventually constant and tends to
zero. Hence $X_n=q\lambda H(n)$ exactly on a tail. Cancel the nonzero
scalar in the recurrence.

* For $k=1$ an affine sequence contradicts unbounded upward jumps.
* For $k=2$, $H(n)=n^2-n+2$. At $n\equiv2\pmod4$ the three consecutive
  values are $0,0,2$ modulo four, impossible in the recurrence.
  See [Quadratic.lean](Quadratic.lean).
* For $k\ge3$, let $D=-Q(-k)\ne0$. At $1-k,2-k,3-k$ the values are
  $D,D/2,D/3$. Modulo $|D/2|$ the first two vanish and the third does
  not. Periodicity supplies arbitrarily late copies of this contradiction.
  See [PolynomialTail.lean](PolynomialTail.lean).

### Nonintegral exponents (paper argument)

For real nonintegral $\alpha>1$ it suffices to assume
$b_n/a_n=1+\alpha/n+o(n^{-\alpha})$. Indeed
$\log(b_n/a_n)-\alpha\log(1+1/n)$ is absolutely summable on a tail
by Taylor expansion. Since $P_{n+1}/a_{n+1}=(P_n/a_n)(b_n/a_n)$,
we have $Z_n\sim\kappa n^\alpha$ for some $\kappa>0$.
Put $\rho_n=Z_{n+1}/Z_n=b_n^2/b_{n+1}$. Then

$$
 \rho_n=F(n)+o(n^{-\alpha}),\qquad
 F(t)=\frac{(1+\alpha/t)^2}{1+\alpha/(t+1)}.
$$

Starting with $H_0=1$, set $H_{j+1}(t)=F(t)H_j(t+1)-H_j(t)$.
These rational functions are $O(t^{-j})$ at order $j$ since a forward
difference of a rational function of that order gains one inverse power
and $F(t)-1=O(1/t)$. Induction using the ratio gives
$\Delta^j Z_n/Z_n=H_j(n)+o(n^{-\alpha})$ for each fixed $j$.
For $d=\lceil\alpha\rceil$ it follows that $\Delta^d Z_n\to0$.
Rationality would imply $\Delta^d X_n\to0$, hence eventual vanishing
and polynomial growth of degree at most $d-1$, contrary to
$X_n\sim q\kappa n^\alpha$.

## Three successive denominators

[Orbit263.weighted](Orbit.lean) excludes a rational sum if for every
$\epsilon>0$ we eventually have $\Delta^2 Z_n\le\epsilon P_n/L_n$.
Indeed $v_n\mid qL_n$ by subtracting the finite prefix, whence
$G_n=qP_n/v_n\ge P_n/L_n$. Unbounded upward jumps force infinitely
many positive second differences of $X$. Each is divisible by $G_n$
because $G_n$ divides the three successive values. Since $R_n\to0$
and $P_n/L_n\ge1$, rationality would force

$$
 \limsup_n (L_n/b_n)(\rho_n\rho_{n+1}-2\rho_n+1)\ge1/q.
$$

[Orbit263.three](Orbit.lean) gives a simpler sufficient condition.
For constants $c<2$ and $K>0$ assume eventually
$\rho_n\le1+c/n$ and $n^2(\rho_n\rho_{n+1}-2\rho_n+1)\le K$.
The first bound gives $Z_n/n^2\to0$ by product comparison, so the
second makes $\Delta^2 Z_n$ eventually smaller than any positive
constant. For example $b_n/a_n=1+3/(2n)+O(n^{-2})$ gives
$\rho_n=1+3/(2n)+O(n^{-2})$ and the curvature is
$(\rho_n-1)^2+\rho_n(\rho_{n+1}-\rho_n)=O(n^{-2})$.

## Other necessary conditions

* [Cumulative263.dyadic](Cumulative.lean) checks a finite inequality
  sufficient for both [logarithmic bounds](Reduced.md#how-much-cumulative-cancellation-is-necessary).
  Let $s=m-K+1\ge0$, $n\ge m$, $u_n\ge u_m+v_m$, with each intervening
  upward jump at most $K$. Assume $v_m\ge a_m$, $b_i\le2a_i$ for $i\ge s$
  and a positive threshold separating $v_0,b_0,\ldots,b_{s-1}$ below
  from all $b_i$ for $i\ge s$ above (ties allowed). Then
  $a_s^2\le 2^{2(K-1)}\prod_{m\le j<n}g_j$. The prime-power allocation
  to the prefix LCM prevents counting the same factor twice. These size
  assumptions hold for large $m$ with $K$ fixed. The passage to limits
  remains a paper argument.
* [Branch263.apart](Branch.lean) allows different cancellation factors
  for two predecessors of the same reduced $w/v$ with $w>1$.
  Indeed $b^2 u=g(v+b w)$ for predecessor numerator $u$.
  Choose a common multiple $L$ of both factors $g$ and compare the
  scaled numerators $Lu/g$. If the smaller is $y$ and $Lw<2y$,
  their difference cannot be one or two. The descent from the
  [backward argument](Backward.lean) would give $y=Lw$, forcing $w\mid v$.
* For $x_n=1/T_n$ and $r_n=b_n-x_n$ one has
  $x_{n+1}=x_n(x_n+r_n)/r_n$. Put $d_n=\log(x_n/a_n)$ and
  $f_n=\log(r_n x_n/(x_n+r_n))$. [Tracking.lean](Tracking.lean)
  checks $d_{n+1}=2d_n-f_n$ and, for bounded $d$,
  $d_m=\sum_{j\ge0}f_{m+j}/2^{j+1}$. Here $f_n\to0$ since $r_n\to1$.
  If $f_m>0$ dominates all future absolute values, $d_m>0$.
  Negate both sequences for the opposite sign. If $f$ stays
  nonnegative from $m$ onward, $d_m\ge f_m/2$. These constraints
  still allow a sequence of decreasing deviations.

## Exact finite searches

The centered update chooses $b=1+\lfloor x+1/2\rfloor$ with $x=v/u$.
Any rational counterexample follows this rule eventually since $b-x\to1$.
For this map $1/2<r\le3/2$ and $z=x/a$ updates to $z^2/r+z/a$.
Thus $z\ge3/2$ is absorbing, as is $z\le1/4$ for $a\ge4$.
A unit numerator gives $x'=x(x+1)$ for integral $x$ and stays a unit
numerator, contradicting $u_n\to\infty$.

[search_orbit.py](search_orbit.py) checked all 5,021 reduced seeds
$0<u/v<1$ with $v\le128$ at each initial index from zero through four.
The maximum steps to one of these certificates were 8, 6, 6, 0, 0
respectively. Larger starting indices are already below the threshold.
This does **not** exclude sums of denominator at most 128 since the
centered rule may start much later with a much larger tail denominator.

For the gap-three family in [Reduced.md](Reduced.md), take $6\mid y$, $y>0$.
The two inputs are $y/((2y+1)(y+1))$ and $(y+3)/(2(y+1)(y+2))$.
Look for a cancellation-free predecessor with $2\le b\le10000$,
$3y\le2b^2\le5y$ and predecessor numerator within 20% of the current
numerator. The condition $b^2\mid v+b u$ is solved by splitting the odd
part via CRT and lifting roots, with bitwise lifting for the power of two.
The size band ensures $y<b^2$. There were 201 and 791 distinct $y$
respectively, with no overlap. One further cancellation-free step with
the same numerator tolerance gave just $(y,b,h)=(35334,259,16)$ on the
second side, where $h$ is the earlier denominator. This search does
not bound general branching.

## Attribution and replay

The centered rule is due to [Koizumi, Corollary 3](https://math.colgate.edu/~integers/aa28/aa28.pdf).
See also [i-qedaudit's upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/dbac13fc88af0f6553dc5753b6a6240bbe097851/reductions/Erdos263.erdos_263.parts.i.R1.H2.R1.lean)
and [Davis on dyadic approximation](https://itsdavis.com/solved-conjectures/results/erdos-263-dyadic/).
For imported Lean dependencies and project setup see the
[replay notes](README.md#replay-and-attribution). These files are local
research modules. They do not constitute a root submission.

From the repository root with the prepared Formal Conjectures project run

```sh
repo=$PWD
(cd "$OMA_FC" && "$repo/scripts/capped.sh" timeout 1800 "$repo/problems/erdos263/check-orbit.sh")
python3 problems/erdos263/test_reduced.py
python3 problems/erdos263/test_orbit.py
python3 problems/erdos263/search_orbit.py
z3 problems/erdos263/orbit.smt2
```

The script rebuilds the ten earlier axiom reports and checks fifteen
additional reports. The Python suites contain six and eight tests.
The SMT file checks four local inequalities or identities followed by
a satisfiable control. Expect four unsat answers and one sat.
