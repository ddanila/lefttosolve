# Erdős 263(i) — the cost of prime losses and long runs of threes

Assume a rational counterexample with positive integral inputs $b_i$ and
$2^{2^i}/b_i\to1$. Write its tails as reduced fractions $u_i/v_i$.
[Joint263.necessary](Joint.lean) gives $u_i\to\infty$ and

$$
 b_i u_i=v_i+g_i u_{i+1},\qquad b_i v_i=g_i v_{i+1},\qquad
 r_i=g_i u_{i+1}/u_i\to1.
$$

A clean step here means $g_i=1$. The unrestricted problem and even
the case $u_{i+1}\le u_i+3$ eventually remain open. The latter case
now requires arbitrarily long runs of clean rises of exactly three.
[Merger263.runs](Merger.lean) checks arbitrary finite lengths.
The elementary construction below and the finite prime-19
calculation are separate from that Lean proof.

## Paying for many prime losses

[Repayment.lean](Repayment.lean) treats any finite set $S$ of distinct
primes dividing $v_m$ and absent from $v_n$, $m\le n$. They need not
disappear together or stay absent in the intervening steps. Put
$P=\prod_{p\in S}p$, $L_i=\operatorname{lcm}_{j<i} b_j$ and
$f_i=\gcd(L_i,b_i)$. If $P\mid L_m$, then

$$
 P^3\mid\prod_{i=m}^{n-1}g_i f_i.
$$

Indeed each prime costs a square in $g$ and another factor in $f$.
Coprimality combines the divisibilities. This uses our
[power-loss lemma](Persistence.lean). Compare Cook's
[repair costs for families](https://github.com/wcook04/plectis-erdos/blob/main/lean/ErdosProblems/Erdos243/RepairEntropy.lean),
which use different bookkeeping.

For sufficiently late $m$, take any $D\le u_j$ for $m<j\le n$.
Without any jump bound or prefix LCM condition we have

$$
 D\sum_{p\in S}p^2+2u_n\le 2u_m+
 2\sum_{i=m}^{n-1}\max(0,u_{i+1}-u_i).
$$

For each $i$ collect all the $p\in S$ with $p^2\mid g_i$. Every prime
is collected at least once. At a nonempty step their squares sum to
at most their product, which divides $g_i$. Hence $g_i\ge4$ and
$r_i<4/3$ give $2(u_i-u_{i+1})\ge g_i u_{i+1}$. This charges a
simultaneous loss only once. Summing proves the displayed bound.

At a future minimum $m$ of $u$ under an eventual upward cap $J$,
this yields

$$
 2J(n-m)\ge u_m\sum_{p\in S}p^2.
$$

For $J=3$ the coefficient is **6**. The theorem `clear` guarantees
arbitrarily late simultaneous absence for any fixed finite set
excluding 3. The lower bound applies to **every** such clearance.

### A consequence for elapsed time

Under the three-unit cap, let $n$ clear every prime of $v_m$ except
possibly 3, at a time $n\ge m$. For each fixed $B>1$ and all
sufficiently late future
minima $m$, one has $n-m>B^m$. To see this, [active support](Support.lean)
gives more than $2m/3$ primes in $v_m$. Discard the at most
$\lceil\sqrt m\rceil$ small ones and the finitely many prime factors
of $v_0$. Every remaining prime occurred in an earlier input by the
denominator recurrence. More than $m/2$ remain. By
[prefix separation](Crowding.lean), successive ones have ratio
greater than any fixed integer $C>B$. Their maximum squared exceeds
$C^{m-2}$, so the elapsed-time bound proves the claim. This deduction
is on paper. It permits sparse clearances. The height bound on a CRT
crossing supplies no upper bound on the number of steps needed.

## A moving threshold for general jump bounds

[Moving263.crossing](Moving.lean) starts at a future minimum $u_m\ge4$
with all future rates below 2. Choose pairwise coprime moduli
$p_0,\ldots,p_{K-1}>1$, with $p_0$ guarding the endpoints of a
width $K+1$ block against jumps at most $J$ as in
[ShortBlock263.Guard](ShortBlock.lean). Let $P$ be their product.
Choose a prime $q>P$ in $v_m$. Up to the first height at least
$u_m+Pq$, the prime $q$ cannot disappear. Losing it requires
$q^2u_m<2(u_m+Pq)$, which is impossible. The CRT thus forces a jump
above $J$ or a visit to a multiple of some $p_i$ with $0<i<K$.
Here $K,J$ and the moduli can be chosen anew at every start.

For an eventual fixed cap $J\ge3$, take $K=J-1$ and any prime
$p_0\mid J$. The theorem `frequent` forces arbitrarily late visits to
the union of the multiples of any $J-2$ other pairwise coprime moduli
coprime to $p_0$. At most $J-3$ primes distinct from $p_0$ can
therefore divide every sufficiently late denominator. For $J=6,10,12$
the shorter guards in [Residues.lean](Residues.lean) save one more
modulus subject to coprimality with their guard.

| Jump cap | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|
| Minimum endpoint guard width | 4 | 5 | 5 | 7 | 8 | 9 | 9 | 11 | 11 |
| Example starting residue | 0 | 0 | 10 | 0 | 0 | 0 | 6 | 0 | 22 |

The table searches endpoint guards only, over a full period of all
tested jumps. For growing bounds the condition $P<q$ is a real
restriction. The theorem gives no guarantee of such a prime for an
arbitrary prescribed growth rate.

## Two forced rises in Lean

Return to the cap of three. Let $4\mid P$, $3\nmid P$, and prescribe
$x\equiv r\pmod P$ with $4\mid r$. At arbitrarily late positions
[Turnover263.wall](Turnover.lean) supplies a level
$x\equiv1\pmod3$ and a prime $q$ dividing $x+1$ that stays in the
denominators until the orbit reaches a height strictly above $x$.
More precisely, the proof of `wall` starts at $m$ with $q>P$,
$q^2\ge m$ and $q\mid v_m$, sets $H=u_m+3Pq+1$ and stops at the
first $n$ with $u_n\ge H$. It finds $u_m<x<H$. Such primes are
available at every sufficiently late start by active support.

Take the last $i$ before this stop with $u_i<x$. Crossing to $x+1$
is forbidden by reduction. Crossing to $x+2$ would have to start at
$x-1$, giving two adjacent multiples of 3. Thus $u_{i+1}=x$.
The next height stays at least $x$, cannot be $x$ or $x+2$ by
adjacent coprimality, and cannot be $x+1$. It is $x+3$. Both rises
are clean since the rates are below 2.

Eliminating $v$ gives, for incoming rise $d=x-u_i$,

$$
 3\equiv b_i^2d\pmod x.
$$

Reduction modulo four forces $d=3$. This is
[DoubleRise263.forced](DoubleRise.lean). Compare the square
condition at a numerator zero in
[Cook's cubic argument](https://github.com/wcook04/plectis-erdos/blob/main/paper/243/erdos-243-reciprocal-tail-rigidity.tex).
The [Lean cubic theorem](https://github.com/wcook04/plectis-erdos/blob/main/lean/ErdosProblems/Erdos243/PaperCompleteR21/SquareSpecialisationUnconditional.lean)
requires a precise asymptotic expansion. We use only the local
square relation on consecutive clean steps.

## Arbitrarily long runs

The Lean proof uses [Nonresidue263.patternFrom](Nonresidue.lean),
which picks fresh primes instead of composite moduli at each step.
[Turnover263.highWall](Turnover.lean) increases the target height
to $u_m+3Pq+1+3P$ and uses an eventual lower bound of 24 instead of
16 to protect the prime. [DoubleRise263.protectedRun](DoubleRise.lean)
keeps the lower barrier and the final height in the conclusion.
This gives enough space for induction when $P>L+1$, without a
separate congruence on the initial height $u_m$.

### Alternative elementary construction

Fix $L\ge1$. We will force $L$ outgoing clean rises from $x$, in
addition to the incoming rise. The aim is to prescribe $x$ so that
for every $1\le k<L$, the congruence

$$
 d\equiv3z^2\pmod{x+3k},\qquad -3k\le d\le3,\quad d\ne0
$$

forces $d=3$. The following moduli are explicit and need no prime
distribution theorem.

1. Let $B=8\operatorname{lcm}(1,\ldots,3L)$ and $M_k=Bk-1$.
   They are pairwise coprime since a common prime divides the
   difference of the indices and hence $B$. Each is $-1$ modulo
   eight and modulo every odd prime up to $3L$. By quadratic
   reciprocity the Jacobi symbol of every positive integer up to
   $3L$ against $M_k$ is one. Indeed each odd prime factor has
   symbol one because the two reciprocity signs cancel, and 2 has
   symbol one. Thus $(-3e/M_k)=-1$ for $1\le e\le3k$.
2. Take $D$ equal to $4B\prod M_k$ with all powers of 3 removed,
   doubling if necessary to give $D\equiv1\pmod3$. Put
   $N_k=8D(1+3k)-1$. They are $7$ modulo 24 and coprime to every
   $M_j$. A prime common to two $N_k$ would divide their index
   difference, hence divide $D$ or equal 3. Both are impossible.
   We have $(3/N_k)=(6/N_k)=-1$.
3. By CRT choose $x\equiv0\pmod4$ and
   $x\equiv-3k\pmod{M_kN_k}$ for every $k$. Use the resulting
   residue $r$ modulo $P=4\prod M_kN_k$, enlarging the power of 2
   if needed to ensure $P>3L+3$. All moduli are coprime to 3.
   Multiplying the candidate congruence by 3 makes $3d$ a square.
   The negative candidates fail modulo $M_k$ and the positive
   candidates 1 and 2 fail modulo $N_k$.

To ensure enough steps after the last crossing, first use
[Turnover263.recurrent](Turnover.lean) to select arbitrarily late
$m$ with $u_m\equiv r+3L+2\pmod P$. Choose $q,x,H,n$ as above.
The positive difference $H-x$ is $3L+3$ modulo $P$, so the stop is
at least $3L+3$ levels above $x$. We may take $x>6L$ and all
subsequent rates below $4/3$.

Induct along the run starting at $x$. At $y=x+3k$ the next height
is at least $x$ by the last crossing, and the stop has not yet been
reached. Therefore $g<(4/3)y/x<2$. The next step is clean. Its
signed increment $d$ lies in $[-3k,3]$ and is nonzero by adjacent
coprimality. With the preceding rise of three,
[Jump263.jump](Jump.lean) gives exactly the congruence above.
This proves the induction. In particular any uniform upper bound
on lengths of clean +3 runs would rule out the three-unit cap.

### What these runs force modulo 19

On a clean +3 run write $s=u/3$ and $w=v/3$ in the field modulo a
prime $p\ne3$. At $s\ne0$ the update is

$$
 b=(s+1+w)/s,\qquad w'=bw,\qquad s'=s+1.
$$

At $s=0$ the outgoing numerator equation requires $w=-1$. For
$p=19$, iterating from $s=1$ through $18$ leaves only the starting
value $w=-1$ capable of reaching that terminal value. This finite
claim was checked by both forward and backward enumeration in
[test_repayment.py](test_repayment.py). The numbers of permitted states
going backwards from $s=0$ are
$1,2,2,2,2,2,3,6,8,8,8,5,7,2,4,4,5,6,1$.
The constant $-1$ solution forces $b=1$ modulo 19 throughout these steps. At a zero between
two complete cycles it also forces $b=1$ since $w'=bw$. Thus
arbitrarily long such runs contain arbitrarily long stretches with
$v\equiv-3$ and $b\equiv1$ modulo 19. The search in [runs.py](runs.py)
found 19 as the only prime with this uniqueness among $5\le p\le1000$.

Also $u\equiv1\pmod3$ throughout our runs. Modulo 3 the denominator
update is $v'=v(1+v)$, which reaches zero within two steps. Therefore
the interior inputs above satisfy $b\equiv1\pmod{57}$.
In fact $b$ is odd away from the last two steps. The next two
numerators have opposite parity, and $b$ divides both corresponding
denominators. Reduction at the even numerator excludes an even $b$.
Consequently these stretches have $b\equiv1\pmod{114}$.

There is also a lift at 17 positions out of each 19 in a complete
cycle. Put $z=v+3$. The clean +3 equations imply

$$
 z=u(b-1),\qquad uz'=z(u-3+z).
$$

At $s=1$, both $z$ and $u-3+z$ are divisible by 19, and $u$ is a
unit modulo 19. Thus $19^2\mid z'$ at $s=2$, and the second identity
propagates this up to and including $s=0$. At $s=2,\ldots,18$ we can
divide by $u$, obtaining $b\equiv1\pmod{361}$ and hence
$b\equiv1\pmod{2166}$ in the interior.

These restrictions suggest testing fixed rational seeds against the
required residue stretches. No uniform bound on the lengths of such
stretches follows from the dyadic limit alone.

## Controls and remaining gap

- The Jacobi construction was checked for $1\le L\le32$. The modulus
  at $L=32$ has 138877 bits. These checks verify local witnesses.
  They do not require constructing integers of dyadic height.
- The generic polynomial square test detects $n^2-n+2$ at $n=4$
  modulo 7 and misses it modulo 4. Every linear +3 progression
  satisfies the local square test at its zeros. Across reductions
  the correct expression is $b_i^2u_i+g_i g_{i+1}u_{i+2}$ modulo
  $u_{i+1}$. Dropping the factors fails on saved exact trajectories.
- The two-adic order of $v_i-2^{2^i}u_i$ both rises and falls on
  finite examples. A monotonicity argument would require more
  hypotheses. Exact finite dyadic windows accommodate six consecutive
  +3 rises with different starting fractions. The [grid construction](test_reduced.py)
  can use a later starting scale for any fixed length.
- No estimate here forces long runs to occur **often enough** to
  limit the time available for prime loss. Even under the three-unit
  cap arbitrarily long finite runs need not form a single infinite run.

The December 20 upstream refresh found a [bounded-visits proposal](https://github.com/lefttosolve2/open-math-agents/pull/325362)
and a [related telescoping result](https://github.com/lefttosolve2/open-math-agents/pull/312562).
Cook's [finite-horizon residue transport](https://github.com/wcook04/plectis-erdos/blob/main/lean/ErdosProblems/Erdos243/FiniteHorizonResidue.lean)
also treats finite trajectories. None of these supplies the missing
uniform bound. We make no priority claim.

Use the [replay commands](Mass.md#exact-controls-related-work-and-replay)
and run `python3 runs.py` for the modulus sizes and prime search.

[Forced congruences before a multiple](Mergers.md) extends the prime-19
calculation to partial cycles, arbitrary lengths and prime powers.
