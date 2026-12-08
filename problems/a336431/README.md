# A336431 practical-number representations

## One witness in intervals from a quinary base

Write $Q=5^b$ and $B=4Q$. For any integer $n$, take the even and
odd solutions of $h(k)\equiv n\bmod B$ centered in $[-B,B)$,
using the mixed lift in [GapFactorization.lean](GapFactorization.lean).
Their indices agree modulo $Q$: the difference identity has
$5(k+\ell)-3$ coprime to five. They are distinct because their
parities differ.

The distance between these two indices is a multiple of $Q$ and
lies in $[Q,2B-Q]$. If they have opposite signs, the distance is
the sum of their absolute values. If they have the same sign,
the smaller absolute value is at most $B-Q$. In either case
one index has absolute value at most $B-Q/2=7Q/2$. Consequently
its offset is bounded by
\[
h(k)\le \frac{245Q^2+42Q}{8}.
\]

The base $B$ is practical by the ordered prime-factor criterion
and has $\sigma(B)+1=(35Q-3)/4$. Every positive $Bq$ with
$q\le \sigma(B)+1$ is practical by the practical multiplication
bound. Thus every integer in the interval
\[
\frac{245Q^2+42Q}{8}<n\le35Q^2-3Q
\]
has a representation with one of the two centered indices.
The lower bound makes $n-h(k)$ positive, and the upper bound
makes $(n-h(k))/B\le \sigma(B)+1$.

These intervals certify one witness and leave gaps between
successive powers of five.

## Two witnesses on most residues, for every binary exponent

More generally take $B=2^aQ$ with $a\ge 2$ and let
$C=B-Q/2$. The same distance argument gives at least one centered
index of absolute value at most $C$ in every residue class of
$h(k)$ modulo $B$. Each residue has exactly one centered index
of each parity. Since $Q$ is odd, $C$ is a half-integer and
the centered interval contains exactly $Q$ indices with absolute
value greater than $C$. No two of those indices can give the same
residue, because at least one index in each residue lies within
the cutoff. Therefore exactly $B-Q$ residue classes have both
indices within the cutoff.

For every integer $n$ in
\[
\frac{5C^2+3C}{2}<n\le B(\sigma(B)+1),
\]
both centered indices in those $B-Q$ classes give positive
practical differences. Thus every complete block of $B$ consecutive
integers in the interval has at least $B-Q$ integers with two
witnesses. The other $Q$ classes still have at least one witness.

For each fixed $a\ge 2$ these intervals are nonempty for sufficiently
large $b$. With $\eta=2^{-a}$, the upper endpoint divided by $B^2$
tends to $(5/2)(1-\eta/2)$ and the lower endpoint divided by $B^2$
tends to $(5/2)(1-\eta/2)^2$. Their difference is positive. Taking
larger fixed $a$ increases the guaranteed fraction $1-\eta$ inside
each interval, while narrowing the interval as a fraction of $B^2$.

## Exact residue test for the cutoff

For fixed $Q=5^b$, let $t$ be the unique representative in
$[-(Q-1)/2,(Q-1)/2]$ satisfying $h(t)\equiv n\bmod Q$.
The discarded centered indices modulo $2B$ are exactly the
representatives of $t'-B$ for $t'$ in this short interval. Indeed,
$t'\ge0$ gives the left end of $[-B,B)$, and $t'<0$ gives its right
end after adding $2B$.

The offset is periodic modulo $B$ under index shifts of $2B$.
For any integer $t'$,
\[
h(t'-B)-h(t')=\frac B2(5B-10t'+3)\equiv B/2\pmod B,
\]
because $B$ is even. Therefore the cutoff discards one centered
index of $n$ exactly when
\[
n-h(t)\equiv B/2\pmod B.
\]
Equivalently, the integer $(n-h(t))/Q$ is divisible by $2^{a-1}$
and has odd quotient after division by $2^{a-1}$.

For fixed $Q$ and $n$, at most one binary exponent $a\ge2$ can
fail this cutoff test. This statement concerns the residue test.
Using a different exponent also changes the size interval required
for the practical multiplication bound.

## Coverage limit of these intervals

Varying both exponents in the centered cutoff intervals above
still leaves most inputs outside the certified ranges. To see
this, use logarithmic density, weighting each positive integer
$n$ by $1/n$ and normalizing the weight through $X$ by $\log X$.

For fixed $a\ge2$ write $u=1-2^{-a-1}$, so $C=uB$. The lower
endpoint is at least $(5/2)u^2B^2$. The upper endpoint is at most
$(5/2)uB^2$, by the exact geometric sums for $\sigma(2^a5^b)$.
Thus each interval has logarithmic width at most $-\log u$.
As $b$ increases, the lower bounds on the endpoints grow
by a factor of 25, so at most $1+\log X/\log 25$ such intervals
can contribute through $X$ for any fixed $a$.

The sum of $1/n$ over integers in one interval is at most its
logarithmic width plus the reciprocal of its lower endpoint,
by integral comparison. Summed over all $(a,b)$, the reciprocal
errors are bounded by a convergent geometric series in $4^{-a}$
and $25^{-b}$. Also $-\log(1-y)\le y/(1-y)$, so
\[
\sum_{a=2}^{\infty}-\log(1-2^{-a-1})
 \le \frac{8}{7}\sum_{a=2}^{\infty}2^{-a-1}
 =\frac27.
\]
The union of all the intervals therefore has upper logarithmic
density at most $2/(7\log 25)<0.09$. Covering every input needs
more than these uniform size intervals, even before accounting
for the residue classes with just one guaranteed witness.

## Eventual heptagonal coverage under Dirichlet GRH

The [reflection argument](../../CANDIDATES.md#a336431-reflection-gives-two-witnesses-in-coarse-bands-with-an-odd-factor)
gives two witnesses for sufficiently large $B=Ap$, where $A\ge16$
is a power of two, $p\le 2A$ is a prime other than two or five,
and $D=40n+9$ is a nonzero square modulo $p$, provided
\[
\frac{17}{10}B^2\le n\le \frac{19}{10}B^2.
\]
A small split prime alone may miss this band. An interval of
split primes lets us fit the band without tuning a prime power.

Fix an integer $j\ge1$ and put $\delta=1/(2(j+1))$.
Choose a power of two $A$ so that
\[
x^j=\frac{\sqrt{10n/19}}{A}
 \in [4^{-j}n^{j\delta},2\cdot4^{-j}n^{j\delta}).
\]
Set $\mu=(19/17)^{1/(2j)}>1$. Any product $d$ of $j$ distinct
primes from $(x,\mu x]$ then satisfies
\[
\frac{17}{10}(Ad)^2\le n\le\frac{19}{10}(Ad)^2.
\]
Also $A>4^j\sqrt{10/19}\,n^\delta/2$, while
$\mu x<(19/17)^{1/(2j)}2^{1/j}n^\delta/4$. Thus every prime
factor of $d$ is less than $2A$, as required by the practical
criterion for $Ad$.

If $D$ is nonsquare, use the primitive quadratic character of
$\mathbb Q(\sqrt D)$, with conductor at most $4D$. Under GRH
for Dirichlet $L$-functions, the character-weighted prime sum
on this interval is $O(\sqrt{x}\log^2(4Dx))=o(x)$ for fixed $j$.
The prime-power terms can be removed within the same error.
The ordinary prime sum on the interval is $(\mu-1)x+o(x)$,
and primes dividing $D$ have total weight at most $\log D$.
Adding the two prime sums therefore shows that the primes for
which $D$ is a nonzero square have weight $(\mu-1)x/2+o(x)$.
If $D$ is square, every prime outside its divisors qualifies.
See [Montgomery and Vaughan, Theorem 13.7](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/17.0_pp_419_451_Conditional_estimates.pdf)
for the conditional character-sum estimate.

There are $\gg_j x/\log x$ qualifying primes. Each $j$-element
subset gives a distinct $d$ with $2^j$ roots of $D$ modulo $d$.
The reflection argument for an odd factor $d$ therefore gives
at least two witnesses from each product. A single witness
with practical summand $m\le n$ uses at most $\log n/\log x$
distinct qualifying primes, since they all divide $m$ and
exceed $x$. This number is bounded in terms of $j$, so the
same witness belongs to only $O_j(1)$ of the chosen products.
The number of distinct witnesses is consequently
\[
\gg_j \frac{n^{j/(2(j+1))}}{(\log n)^j}.
\]
In particular, for every fixed $\varepsilon>0$, Dirichlet GRH
gives $\gg_\varepsilon n^{1/2-\varepsilon}$ witnesses for all
sufficiently large $n$. An effective finite cutoff and the
unconditional heptagonal claim remain open.
