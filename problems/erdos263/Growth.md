# Erdős 263(i) — near-doubling and last exits

The unrestricted question remains open. There are two main results here.

* At each sufficiently late future minimum of the LCM-scaled tail,
  the reduced numerator must grow by any prescribed factor below two
  before either cancellation occurs.
* There is a sufficient condition for irrationality using only the
  inputs at strict future minima of a ratio of integers.

## The input criterion

Let $b_i$ be positive integers, $A_i=2^{2^i}$ and $A_i/b_i\to 1$.
Define $L_i$ as the LCM of the inputs strictly before $i$, with $L_0=1$.
Write $W_i=L_i/b_i$ and $B_i=b_i/A_i$. A strict future minimum is
an index $m$ with $W_m<W_j$ for every $j>m$.

[LastExit263.irrational](LastExit.lean) proves that the series
$\sum_i 1/b_i$ is irrational if some constant $C$ satisfies

$$
W_m(B_m^4-1)\le C
$$

at every sufficiently late strict future minimum. Equivalently, one can
bound $W_m(B_m-1)$ above there, since the other factor
$1+B_m+B_m^2+B_m^3$ tends to four. Recognizing such a minimum requires
control of the infinite future.

Here is the proof. If the sum were rational, choose a positive integer
$q$ clearing its denominator. As in [Quantitative](Quantitative.md), put
$T_i=\sum_{j\ge i}1/b_j=u_i/v_i$ in lowest terms and $U_i=qL_iT_i$.
Then $U_i$ is an integer tending to infinity and $U_i-qW_i\to 0$.

[Records263.withLast](Records.lean) gives arbitrarily large jumps at
arbitrarily late strict future minima of $U$. In the CRT argument,
take a block of heights $[s,s+D]$ in which each height is divisible
by an earlier divisor larger than $D$ that persists on a rise.
Choose the last time $U_i\le s+D$. If $U_i<s$ the rise exceeds $D$
directly. Inside the block the rise is a positive multiple of the
corresponding divisor. Every later height exceeds $U_i$.
This refines the [local record argument](Routes.md) adapted from
[Cook's work on Erdős 243](https://github.com/wcook04/plectis-erdos/blob/main/paper/243/erdos-243-reciprocal-tail-rigidity.tex).

Once the approximation error is below $1/4$, integer separation transfers
these strict minima to $W$ and the jumps in $W$ are unbounded.
For any late such $m$, put $Y_i=B_iW_i/W_m$ for $i\ge m$. Then

$$
Y_i\ge 1/2,\qquad Y_{i+1}W_i\le Y_i^2 W_m
$$

by $L_{i+1}\le L_i b_i$ and $A_{i+1}=A_i^2$. If any $Y_i<1$,
repeated squaring contradicts the lower bound. Two steps now give
$W_{m+1}/W_m\le Y_{m+1}^2\le B_m^4$. Thus

$$
W_{m+1}-W_m \le W_m(B_m^4-1)
$$

at the same indices where the left side is unbounded.
[LastExit263.necessary](LastExit.lean) combines the two arguments.

## Why the numerator must almost double

Write $r_i=b_iT_{i+1}/T_i$, $f_i=\gcd(L_i,b_i)$ and
$g_i=\gcd(b_i u_i-v_i,b_i v_i)$. Then $r_i\to 1$ and

$$
g_i u_{i+1}=r_i u_i,\qquad f_i U_{i+1}=r_i U_i.
$$

The key divisibility is **eventually $g_i\mid f_i^2$**.
[Finance263.square](Finance.lean) uses $v_i\mid\operatorname{lcm}(v_0,L_i)$.
The gcd of that enlarged LCM with $b_i$ eventually equals $f_i$,
since the increasing divisors $\gcd(v_0,L_i)$ stabilize.
Also $g_i=\gcd(b_i u_i-v_i,b_i^2)$ divides $\gcd(v_i,b_i)^2$.
The prefix qualification matters. Subtracting $1/10$ from $1/6$
gives $1/15$ with $g=4$ and empty-prefix $f=1$.

Fix $1<t<2$ and $1<R<2/t$. At every sufficiently late $m$ with
$U_j\ge U_m$ for all $j\ge m$, take the first $n$ with $U_n>tU_m$.
This exists because $U$ tends to infinity. For $m\le j<n$,

$$
f_j U_m\le f_j U_{j+1}=r_j U_j\le RtU_m<2U_m.
$$

Hence $f_j=1$, and the square divisibility gives $g_j=1$.
The positive integer $M_j=U_j/u_j$ stays constant through $n$, so
$t u_m<u_n\le Rt u_m$.
[NearDouble263.crossing](NearDouble.lean) proves this with the
thresholds fixed **before** choosing $m$. No uniform start for all
$t<2$ is asserted. Taking a fresh minimum after each endpoint gives
disjoint intervals, with no bound on the gaps.

[FirstGain263.crossing](FirstGain.lean) separately works at minima of
$uU$ for $(tR)^2<2$. [Overshoot263.overshoot](Overshoot.lean) proves
$r_m<B_m^4$ there for all sufficiently late $m$. The squaring argument
now uses $Y_i=B_i\prod_{j=m}^{i-1}r_j$. All these partial products are
at least one by the product minimum. With [Joint263.rise](Joint.lean)
this forces $B_m^4>1+1/u_m$. The three minima of $W,U,uU$ need not
coincide.

## What happens between intervals

[Finance263.update and accumulated](Finance.lean) give, with
$e_i=f_i^2/g_i$ eventually a positive integer,

$$
M_{i+1}f_i=M_i g_i,\qquad
e_i(M_{i+1}^2u_{i+1})=r_i M_i^2u_i,\qquad
M_n^2\prod_{i=m}^{n-1}e_i=M_m^2\prod_{i=m}^{n-1}g_i.
$$

For example, growth of $M$ by a factor $d$ requires a product of
$g_i$ at least $d^2$ and a product of $f_i g_i$ at least $d^3$.
For any prime $p$, the change in its exponent in $M$ is the exponent
in $g$ minus that in $f$.

On paper, weighting the two recurrences by nonnegative integers $a,c$
with $a+c>0$ gives, for $H=u^a U^c$,

$$
H_n\prod_{i=m}^{n-1}g_i^a f_i^c
=H_m\left(\prod_{i=m}^{n-1}r_i\right)^{a+c}.
$$

At a future minimum of this $H$, a loss costs at least $2^c$
eventually, since either loss implies $f_i\ge2$. For $c>0$ this
protects the first crossing of a rate product above $t$ if
$(tR)^{a+c}<2^c$. The choice $a=0,c=1$ gives the strongest threshold
in this family. Changing the weights also changes the minimizing indices.

### Bounded positive jumps

Assume eventually $u_{i+1}\le u_i+K$. Three restrictions interact.

1. [Adaptive263.jump](Adaptive.lean) applies at every intermediate
   start $j$ of a cancellation-free interval ending at $n$.
   Any $K$ pairwise coprime divisors greater than one of $v_j$ have
   product **greater** than $u_n-u_j$. Otherwise the CRT forces a
   jump exceeding $K$. This includes factors acquired from earlier
   inputs in the interval. At the near-doubling start the product
   therefore exceeds $(t-1)u_m$.
2. [Recovery263.charge](Recovery.lean) gives for every late $m$ and
   every $n\ge m$

   $$
   \sum_{m\le i<n,\ g_i>1} u_i+3u_n\le 3u_m+3K(n-m).
   $$

   Indeed $r_i\le4/3$ eventually, so $g_i\ge2$ gives
   $3u_{i+1}\le2u_i$. After a drop at $i$, returning to $u_i$ at
   $n$ requires $K(n-i-1)\ge u_i-u_{i+1}$. The
   [forced drops](BarriersJoint.lean) include arbitrarily large
   ratios $u_i/u_{i+1}$.
3. At the near-doubling starts, $M_m$ must tend to infinity.
   This paper consequence uses the same local record estimate as
   [FirstGain263.multiplier](FirstGain.lean). If $M_m\le D$,
   every upward step of $U$ through $n$ is at most $DK$.
   The record bound with threshold $DK$ gives $U_n-U_m\le P+DK$
   for a fixed $P$, contradicting $(t-1)U_m<U_n-U_m$.

In fact the paper argument extends to **every late interval with
$g=1$ and bounded starting multiplier**, even if $f$ changes.
Fix $D\ge1$ and start at $M_m\le D$. While $g=1$, the equation
$M_{i+1}f_i=M_i$ makes $M$ nonincreasing. There are at most
$\lfloor\log_2 D\rfloor$ strict drops. Each constant stretch has
$U$ gain at most $P+DK$ by the same record bound, hence $u$ gain
at most that much. Each intervening step adds at most $K$ to $u$.
Writing $s=\lfloor\log_2 D\rfloor$, we get the uniform bound

$$
u_n-u_m\le(s+1)(P+DK)+sK.
$$

Consequently $M_m$ must also tend to infinity along future minima
of **$u$ alone**. Indeed take the first crossing of $t u_m$ there
with $1<t<2$ and $tR<2$. The same minimum argument applied to
$g_i u_{i+1}=r_i u_i$ gives $g_i=1$ up to that crossing.
The gain exceeds $(t-1)u_m$, contradicting the uniform bound if
$M_m\le D$ infinitely often.

There is still no upper bound on the time available for recovery.
The multiplier can grow during the omitted intervals, and the CRT
cannot force enough small divisors of $v_j$.

### Unbounded positive jumps

On a clean run let $d_i=u_{i+1}-u_i$. Each pair of consecutive
steps obeys $d_{i+1}\equiv b_i^2d_i\pmod{u_{i+1}}$.
At an odd prime dividing $u_{i+1}$ with both jumps units,
$d_i d_{i+1}$ must be a square modulo that prime. A reversal of
equal magnitude is impossible there when the prime is $3\bmod4$.
Apply the test separately at each intermediate height. The modulus
changes, so the characters cannot simply be multiplied as if fixed.
[Jump.lean](Jump.lean) retains the outgoing cancellation factor at
the boundary. The argument allows large jumps of both signs.

The next missing result is an obstruction to infinitely many such
intervals on **one fixed rational orbit**. In particular the tests
below allow repeated local gains when the starting fraction changes.
The [fixed-state criterion](Seed.lean) still requires the infinite
continuation and the dyadic limit.

## Exact controls and replay

[The survey](growth.py) uses the centered rule from
[Koizumi, Corollary 3](https://math.colgate.edu/~integers/aa28/aa28.pdf).
For $n=5,6,8$, $k=8,16,32$, $k\le u<2k$, $d=\pm1$ and
$-32\le s\le32$, start with $v=(A_n+s)u-u-d$.
The six-step search uses the [existing bands](quantitative.py).
It uses the enlarged LCM for immediate square divisibility and
checks all 16 positive weight pairs through four. A finite minimum
is tested only against observed endpoints.

* 21,840 starts gave 24,765 accepted steps. Depths one through four
  occurred 19,149, 2,467, 214 and 10 times. There were 402 sign
  reversals among 2,925 eligible adjacent pairs, using the raw
  outgoing difference. The character test passed 2,963 times at
  eligible odd primes through 23. The ordinary prefix gave 9,025 early
  exceptions to square divisibility.
* Eight [grid examples](test_reduced.py) at index eight, with
  $1\le d\le8$ and $u=8d+1$, passed all eight steps and all seven
  crossing targets through $15/8$. The 196 divisor-product checks
  count starts and targets with multiplicity. There were 168 for
  $K=1$ and 28 for $K=2$. In 97 checks the product did not divide
  the starting denominator. No larger $K$ fit the remaining gain.

Run from this directory using the [prepared Lean environment](README.md#replay-and-attribution).
The full route chain checks 137 axiom reports. The seven Python suites
contain 53 tests. Each SMT file has four contradictions and a satisfiable
control. The final control in growth.smt2 tests the abstract threshold
at equality.

```sh
src=$PWD
(cd "$OMA_FC" && "$src/../../scripts/capped.sh" timeout 1800 bash "$src/check-routes.sh")
python3 -m unittest test_reduced test_orbit test_global test_routes test_history test_quantitative test_growth
python3 growth.py
for file in orbit global routes budget growth; do z3 "$file.smt2"; done
```
