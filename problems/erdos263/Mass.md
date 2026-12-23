# Erdős 263(i) — large last exits and the gaps between growth intervals

**The unrestricted problem remains open.** The main new sufficient
condition for irrationality is a convergent series formed from only
some of the inputs. It permits unbounded exceptional jumps. There is
also a restriction on all large primes from the entire input history
if upward jumps of the reduced numerator are eventually at most three.

## An input criterion with no bound on jump size

Let $A_i=2^{2^i}$, let $b_i$ be positive integers with $A_i/b_i\to1$,
and define

$$
L_i=\operatorname{lcm}_{j<i} b_j,\qquad
W_i=L_i/b_i,\qquad B_i=b_i/A_i.
$$

Use $L_0=1$. Call $i$ a strict future minimum if $W_i<W_j$ for every
$j>i$. For a fixed real $K\ge1$, let $S_K$ consist of these minima
at which $W_{i+1}-W_i>K$. [ExitMass263.irrational](ExitMass.lean)
proves that the following condition suffices for irrationality of
$\sum_i1/b_i$ for **any one** such $K$.

$$
\sum_{i\in S_K} \frac{W_{i+1}-W_i}{W_i}<\infty.
$$

[ExitMass263.dyadic](ExitMass.lean) gives a second sufficient condition.
Keep only strict future minima where $W_i(B_i^4-1)>K$ and sum $B_i^4-1$
over them. Convergence suffices, by the [last-exit inequality](LastExit.lean).
The earlier criterion where $W_i(B_i^4-1)$ is eventually bounded above
on all strict future minima makes this sum eventually empty.

### Why rationality forces divergence

The [LCM argument](Growth.md) gives integers
$U_i=qL_i\sum_{j\ge i}1/b_j$ tending to infinity with
$U_i-qW_i\to0$. Use the CRT construction adapted from
[Cook, Section 6](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf)
on the **first** eligible block of heights above $U_a$. Its distance
from $U_a$ is bounded by the fixed period. At the last visit below
or inside this block, the rise crosses the block or is divisible by
an earlier factor larger than the chosen threshold.
[Records263.nearLast](Records.lean) and
[RecordSeries263.nearLast](RecordSeries.lean) preserve that height bound.
The original existence and record estimates remain available.

Taking the approximation error below $1/4$ and the integer threshold
above $qK+1$ gives $W_i\to\infty$ and a constant $C>0$ such that
for every sufficiently late start $a$ some $i\ge a$ belongs to
$S_K$ and $W_i\le W_a+C$. The waiting time can be arbitrarily long.
The transfer of strict minima uses the unit separation of distinct
integer heights.

For every late $a$ and strict future minimum $n\ge a$,
[ExitMass263.account](ExitMass.lean) proves

$$
\log W_n\le\log(W_a+C)+(C+1)
\sum_{i\in S_K\cap[a,n)}\frac{W_{i+1}-W_i}{W_i}.
$$

Indeed if the selected $i$ is at least $n$, then $W_n\le W_i\le W_a+C$.
Otherwise restart at $i+1$. The additional logarithmic cost is at most
$(W_{i+1}-W_i+C)/W_i$ by $\log x\le x-1$, which the selected jump
covers since it exceeds one. Induction accounts for every intervening
interval, including arbitrary decreases.

One possible way to exploit this estimate on a fixed candidate orbit
would be to show that for some $K$ the displayed sum is
$o(\log W_n)$ along arbitrarily late strict future minima with $a$
fixed. This would contradict the estimate. The dyadic limit alone
does not give that bound, as illustrated below.

### Examples on paper

These constructions concern the inputs and require no rationality
assumption. We can prescribe positive targets $T_i\to1$ and choose
pairwise coprime integers $b_i$ with $T_i\le B_i\le T_i+i^{-3}$
eventually. Here is an elementary justification. Start with ones up to
a sufficiently late index. If earlier $b_j\le2A_j$, their product has
logarithm $O(2^i)$. Its $r$ distinct prime divisors have product at
least $r!$, so $r=o(2^i)$ uniformly. Inclusion-exclusion in a block
of $H$ integers counts at least $H2^{-r}-2^r$ integers coprime to that
product. The prescribed interval contains a block of length
$H=\lfloor A_i/i^3\rfloor>4^r$ eventually. This completes the induction.

For such choices, $Y_i=L_i/A_i$ satisfies $Y_{i+1}=B_iY_i$ and
$W_i=Y_i/B_i$.

* **Rare spikes.** Take $T_i=(1+1/i)(1+s_i)$, where $s_i=1/\sqrt i$
  at powers of four and zero elsewhere. The spike series and rounding
  errors converge absolutely, so $Y_i\sim c i$ for some $c>0$.
  Outside the spikes $W_i(B_i^4-1)$ is bounded. At spikes $B_i^4-1$
  is summable. The new dyadic criterion proves irrationality.
  The older boundedness hypothesis fails. Indeed
  $W_{i+1}/W_i=B_i^2/B_{i+1}$, so at spikes
  $W_{i+1}-W_i\sim2c\sqrt i$. Every sufficiently late spike is a
  strict future minimum. The ratio exceeds one up to the step just
  before the next spike, and $W_j\sim cj$ puts every index $j\ge4i$
  above $W_i$. This also explains why a finite prefix test cannot
  recognize these minima in general.
* **A limitation.** Take $T_i=(1+1/i)^2$. Now $W_i\sim c i^2$ and
  $W_{i+1}/W_i=1+2/i+O(i^{-2})$. The jumps tend to infinity. The relative jump sum grows like $2\log n$.
  Thus neither summability nor the proposed little-oh estimate follows
  just from the input limit, even with no shared factors. This says
  nothing about rationality of the example.

## What the exact orbit adds

Use the [joint orbit](Joint.lean) and [previous notation](Fixed.md).
Write the tail as $u_i/v_i$ in lowest terms, $f_i=\gcd(L_i,b_i)$,
$g_i u_{i+1}=b_i u_i-v_i=r_i u_i$ and $g_i v_{i+1}=b_i v_i$.
The LCM recurrence is $f_i U_{i+1}=r_i U_i$, with $r_i\to1$.

### Integer displacement

[Dyadic.lean](Dyadic.lean) uses signed integers
$E_i=v_i-A_i u_i$ and $c_i=b_i-A_i$. It proves

$$
g_i u_{i+1}=c_i u_i-E_i,
$$

$$
g_i E_{i+1}=A_i^2(u_i-g_i u_{i+1})
 + A_i(E_i+c_i u_i)+c_i E_i.
$$

For every interval $[m,n)$ this gives

$$
E_n\prod_{i=m}^{n-1}g_i\equiv
E_m\prod_{i=m}^{n-1}c_i\pmod{2^{2^m}}.
$$

Every later scale is divisible by the starting scale. If the
cancellation product is odd the parity of the right side is the
parity of $E_n$. Dropping an even multiplier can change the answer.
The congruence is a consequence of the exact denominator recurrence,
so it does not by itself provide an independent contradiction.

### A partition with no missing steps

For each sufficiently large positive integer $s$, let $m$ and $l$
be the last indices with $U_m\le s$ and $U_l\le2s$ respectively.
These endpoints are unique. Taking $s$ through successive powers of
two partitions a tail into consecutive intervals $[m,l)$.
[Levels263.blocks](Levels.lean) supplies $m<n<l$ with

$$
U_n>\tfrac32 U_m,\qquad U_l>\tfrac{11}{10}U_n,
\qquad f_j=g_j=1\quad(m\le j<n).
$$

The [near-doubling proof](NearDouble.lean) gives $U_n\le(33/20)U_m$
once all rates are below $11/10$. The last visit below $2s$ has
$U_l>20s/11$, yielding the strict gap estimate. On the entire
remaining interval, including every cancellation,

$$
\prod_{j=n}^{l-1}r_j>\tfrac{11}{10}\prod_{j=n}^{l-1}f_j.
$$

The exact balance also holds between any ordered endpoints. Together
with [the multiplier identity](Finance.lean), on the same interval
$[n,l)$ with $M_i=U_i/u_i$ we have
$M_l\prod f_j=M_n\prod g_j$. Thus a large loss in the reduced
coordinate may be compatible with LCM growth. A uniform upper bound
of $11/10$ on the rate product divided by the shared-factor product
for all admissible splits at arbitrarily large levels would suffice
for a contradiction. No such bound was proved.

## Restrictions under bounded upward jumps

[Crowding263.linear](Crowding.lean) proves that an eventual cap $J$
on $u_{i+1}-u_i$ gives $u_n\le(J+1)n$ and $g_i<n$ for every $i<n$
once $n$ is large. Indeed $u_{i+1}\to\infty$ and
$g_i u_{i+1}\le2u_i$ eventually. The finitely many early cancellations
are absorbed by increasing $n$.

If a prime $p$ occurs in **any** input before $n$ and $p^2\ge n$,
it must divide $v_n$. Failure to enter at its input forces $p\mid g_i$,
then $p\mid v_i$, so the [prime loss lemma](Reduced.lean) would give
$p^2\mid g_i$. Losing the prime later has the same cost.

For $J=3$ this gives a restriction stated entirely in terms of
input prime factors. For each fixed natural $D$, eventually every
pair $p<q$ appearing anywhere before $n$ with $p^2\ge n$ satisfies
$q>Dp$. Indeed use the future lower bound $8+6D$ on $u$ in
[ShortBlock263.pairBound](ShortBlock.lean). If $q\le Dp$ we would have

$$
p^2(8+6D)<2(u_n+3pq)\le2(4p^2+3Dp^2),
$$

which is impossible. This applies at every sufficiently late index,
including those far from minima. To eliminate this branch it suffices
to force such comparable pairs infinitely often on a putative orbit.
A count of the primes alone leaves room for widely separated sizes.

### Forced residue classes and simultaneous prime loss

[Turnover263.ordered](Turnover.lean) changes the role of one interior
level. Assume the three-unit cap. For every sufficiently late $m$ take
a prime $q\ne3$ dividing $v_m$ with $m\le q^2$. Choose **any** integer
$1<P<q$ coprime to 3 and any residue $r$ modulo $P$. There is a
$j\ge m$ with $u_j\equiv r\pmod P$ and $q\mid v_i$ throughout
$[m,j]$. Every earlier height in this interval is below $S=u_m+3Pq$.

Indeed, up to and including the first time $u$ reaches or exceeds $S$,
losing $q$ at step $i$ would give
$$
14q^2\le g_i u_{i+1}<2S\le 8m+6Pq\le14q^2.
$$
Here $u_{i+1}\ge14$ eventually by escape. Choose $u_m\le t<S$ by CRT
so that $3\mid t$, $t+1\equiv r\pmod P$ and $q\mid t+2$. At the
first crossing above $t$, landing on $t+2$ contradicts reduction.
Landing on $t+3$ requires a jump from $t$, violating adjacent
coprimality. Thus the crossing lands on $t+1$.

[Turnover263.recurrent](Turnover.lean) uses active support to find
$q\ge m/2$ at arbitrarily late starts. Hence every residue modulo every
fixed $P>1$ coprime to 3 recurs infinitely often. Lean writes the
residue as $-a$ modulo $P$. Taking $r=0$ and $P$ the product of any
finite set of primes other than 3 clears them **simultaneously** from
$v_j$. In particular, given an earlier denominator, some arbitrarily
late denominators share only a possible power of 3 with it.

This suggests combining the crossing with [Cook's repair bound](https://github.com/wcook04/plectis-erdos/blob/main/lean/ErdosProblems/Erdos243/RepairEntropy.lean).
For example, fix $m$ and take $P$ squarefree dividing both $v_m$
and the prefix LCM, with $3\nmid P$. At a later visit to zero modulo
$P$, [Persistence263.price](Persistence.lean) with $k=1$ gives
$P^3\mid\prod_{i=m}^{j-1}g_i f_i$ by coprimality. The crossing bounds
the height before the visit when a suitable $q>P$ is present at $m$.
It supplies no upper bound on the elapsed time $j-m$, so the orbit
might still have time to pay this cost. The three-unit cap itself
does not follow from the unrestricted hypothesis.

### More than one endpoint congruence

[ShortBlock263.guardedDeadline](ShortBlock.lean) allows a residue class
of starting heights $t$ that forbids every coprime pair $x\le t$,
$y\ge t+K$, $y-x\le J$. The interior $K-1$ levels are assigned to
distinct active primes coprime to the residue modulus by CRT.

[Residues.lean](Residues.lean) gives a general test. If $J>2$ has
coprime divisors $a,b>1$, take $K=J-1$, prescribe $t$ divisible by
$a(J-1)$ and $t\equiv1\pmod b$. The three candidate crossings
from $t$ or $t-1$ have common endpoint factors $J-1$, $a$ or $b$.
This saves one additional active prime at the expense of a larger
modulus. For $J=6$, $t\equiv10\pmod{30}$ works with four active
primes. For $J=p^e$ and any $K<J$, take a positive $t$ in the given class.
One of $t,t-1$ is coprime to
$p$. A full jump from that point gives a coprime crossing. Hence
this endpoint-only improvement cannot handle the three-unit case.

See [the repayment and long-run results](Repayment.md) for a quantitative
lower bound on clearance times and the extension to consecutive rises.

## Exact controls, related work and replay

[dyadic.py](dyadic.py) replays the five longest saved seeds and
checks the signed congruence on every subinterval, the exact product
balances and valuations at two. Their depths are 20, 17, 15, 12 and 1,
with 7, 5, 6, 2 and 1 reduced cancellations. The tests also check
12 grid windows at increasing scales and 15 seeds with a prescribed
initial square cancellation. For the latter, set $x=17$,
$u=p^2x-1$, choose $b$ near $A\sqrt{p^2 x/u}$ divisible exactly once
by $p$ and coprime to $x$, and set $v=bu-p^2x$. The first step has
$g=p^2$ and $f=p$ using the seed-enlarged LCM. These are finite
arithmetic controls. No infinite continuation is inferred.

The literature refresh included [Koizumi's centered expansions](https://math.colgate.edu/~integers/aa28/aa28.pdf),
[Duverney's Theorem 3.1](https://www.ms.u-tokyo.ac.jp/journal/pdf/jms080206.pdf),
[Bado's prime support estimates](https://www.researchgate.net/publication/413940355_Prime-Support_Rigidity_and_Primitive_Pseudo-Greedy_Dynamics_Partial_Progress_on_Erdos_Problem_243)
and [Cook's criteria](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf).
The upstream [bounded-visits sibling](https://github.com/lefttosolve2/open-math-agents/pull/325362)
and [telescoping bound for 243](https://github.com/lefttosolve2/open-math-agents/pull/312562)
do not close [the unrestricted target](Seed.lean). No priority claim
is made. The remaining task is to exploit the fixed rational orbit
to control either the large last exits or the intervening growth.

From this directory use the [prepared Lean environment](README.md#replay-and-attribution).
The full route chain checks 721 reports. The Python suites contain
239 tests. The ten SMT files give 39 contradictions and ten satisfiable controls.

```sh
src=$PWD
(cd "$OMA_FC" && "$src/../../scripts/capped.sh" timeout 1800 bash "$src/check-routes.sh")
python3 -m unittest test_reduced test_orbit test_global test_routes test_history test_quantitative test_growth test_fixed test_dyadic test_repayment test_mergers test_words test_wordscan test_overlap test_cycles test_primecollapse test_aggregate test_traces test_decisive test_radical test_retained test_frequency test_lifts test_normal test_error_pair test_gap_decode test_prime_history test_skip_cost test_modular_cost test_singleton test_event test_quotient test_power test_cross test_interleave
python3 error_pair.py
python3 gap_decode.py
python3 prime_history.py
python3 skip_cost.py
python3 modular_cost.py
python3 singleton.py
python3 quadratic_cover.py
python3 genus_two.py
python3 quotient_sieve.py
python3 -c 'from quotient_cert import generate, Path; assert generate() == Path("QuotientWords.lean").read_text()'
gp -fq -s 256M --default breakloop=0 --default recover=0 quotient_heights.gp </dev/null
python3 smooth_cover.py
python3 event_control.py
python3 event_power.py
python3 cross_cost.py
python3 quotient_audit.py
python3 phase_sieve.py
python3 phase_mod.py
python3 dyadic.py
for file in reduced crossing orbit global routes budget growth fixed dyadic repayment; do z3 "$file.smt2"; done
```
