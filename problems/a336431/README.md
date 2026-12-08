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

## Unconditional exceptional-set bound from a fourth moment

For all but $O(X^{1/2}(\log X)^2)$ positive integers $n\le X$,
the number of heptagonal representations is
$\gg n^{1/4}/\log n$. Use the same reflection band, but count
exceptions to the existence of many primes rather than asking
for prime distribution separately for every $n$.

Fix $\rho=21/20<19/17$ and consider $N\le n\le\rho N$.
Choose a power of two $A$ so that
\[
x=\frac{\sqrt{10\rho N/19}}{A}
 \in [N^{1/4}/4,N^{1/4}/2).
\]
Set $y=\sqrt{10N/17}/A$. Then $y/x=\sqrt{19/(17\rho)}>1$
is fixed. Every prime $p\in(x,y]$ satisfies $p\le2A$ and puts
$B=Ap$ in the reflection band for every $n$ in the block.
Let $P$ be the number of these primes, so
$P\asymp N^{1/4}/\log N$ by the prime number theorem.

Put $S(n)=\sum_{x<p\le y}(\frac{40n+9}{p})$. Expand
$\sum_{N\le n\le\rho N}S(n)^4$ into ordered prime quadruples.
If every prime appears with even multiplicity, the summand
contributes at most $O(N)$ for each of $O(P^2)$ quadruples.
Otherwise let $q>1$ be the product of primes occurring an
odd number of times. Their symbol product is a primitive
quadratic character modulo $q$. Each distinct prime with
positive even multiplicity contributes the indicator that
it does not divide $40n+9$. Inclusion-exclusion over these
primes leaves a bounded number of sums along arithmetic
progressions whose steps are coprime to $q$. Since $40$ is
coprime to $q$, each is an incomplete primitive character
sum along an invertible affine progression modulo $q$.

Such a sum is $O(\sqrt q\log(2q))$. To see this, discard
complete periods, use the primitive Gauss-sum bound $\sqrt q$
for the discrete Fourier coefficients before normalization,
and sum the geometric-series bounds for the Fourier transform
of the remaining interval. As $q\le y^4$, the odd-multiplicity
terms together are $O(P^4 N^{1/2}\log N)$. Thus
\[
\sum_{N\le n\le\rho N}S(n)^4
 \ll NP^2+P^4N^{1/2}\log N.
\]

Only $O(1)$ primes in the interval divide $40n+9$, since each
exceeds $N^{1/4}/4$. If fewer than $P/4$ primes give symbol
$+1$, then $S(n)\le -P/2+O(1)$. The fourth moment shows that
there are at most
\[
O(N/P^2+N^{1/2}\log N)=O(N^{1/2}(\log N)^2)
\]
such inputs in the block. Each remaining input has at least
$P/4$ primes giving two witnesses by reflection. Each witness
is counted for only $O(1)$ primes, because they all divide its
summand, which is at most $n$. Summing the exceptional bound
over geometric blocks gives the asserted bound through $X$.
This leaves the pointwise exceptional inputs open.

### Products of primes and higher moments

For any fixed $j\ge1$, the same argument gives at least
\[
c_j\,\frac{n^{j/(2(j+1))}}{(\log n)^j}
\]
distinct witnesses for all but
$O_j(X^{1/2}(\log X)^{j+1})$ positive integers $n\le X$,
with no GRH assumption.

To keep the prime interval fixed throughout a block
$N\le n\le\rho N$, choose $A$ so that
\[
x^j=\frac{\sqrt{10\rho N/19}}{A}
 \in [4^{-j}N^{j/(2(j+1))},2\cdot4^{-j}N^{j/(2(j+1))}).
\]
Use primes in $(x,\mu x]$ with $\mu=(19/(17\rho))^{1/(2j)}>1$.
Then every product $d$ of $j$ such primes puts $Ad$ in
the reflection band for the entire block. The prime factors
are less than $2A$, since $A\asymp_j N^{1/(2(j+1))}$ and the
same displayed endpoint comparison as in the conditional
construction applies with the additional factor $\sqrt\rho$
in the lower bound on $A$.

Set $k=j+1$ and expand the $2k$-th moment of the character
sum over this prime interval. The tuples with all prime
multiplicities even use at most $k$ distinct primes, and
contribute $O_j(NP^k)$. For every other tuple the primitive
character conductor is at most $(\mu x)^{2k}$. Excluding
even-multiplicity primes by inclusion-exclusion costs at
most a constant depending on $j$. The incomplete character
sum is therefore $O_j(x^k\log x)=O_j(N^{1/2}\log N)$.
After dividing by a constant times $P^{2k}$, the number
of inputs with fewer than $P/4$ split primes is bounded by
\[
O_j(N/P^k+N^{1/2}\log N)
 =O_j(N^{1/2}(\log N)^{j+1}).
\]

For each other input there are $\gg_j P^j$ suitable
squarefree products. A witness can occur for only
$O_j(1)$ products, because its summand has at most
$\log(\rho N)/\log x=O_j(1)$ prime factors in the interval.
This gives the stated witness count. The exceptional
bounds sum over geometric blocks with no additional log
factor. In particular, for any fixed $\varepsilon>0$, almost
all inputs have $\gg_\varepsilon n^{1/2-\varepsilon}$
witnesses with an exceptional count
$O_\varepsilon(X^{1/2+\varepsilon})$.

### The exceptional set is supported on few squarefree kernels

Keep the block $N\le n\le\rho N$ and the prime interval from the
higher-moment argument. Write $40n+9=d t^2$ with $d$ squarefree.
Both $d$ and $t$ are odd, and $d\equiv1\bmod4$. The character sum
\[
S_d=\sum_{x<p\le\mu x}(d/p)
\]
differs from $S(n)$ only at primes dividing $t$, of which there
are $O_j(1)$ in the interval. Any input with fewer than $P/4$
qualifying primes therefore has $|S_d|\ge P/3$ for large $N$.

Set $r=2(j+1)$, so $x^r\asymp_j N$. In the expansion of $S_d^r$,
the ordered tuples with a repeated prime contribute a total
$O_j(P^{r-1})$. The other tuples give
\[
\sum_{q\le(\mu x)^r}^{*} a_q(d/q)
\]
over odd squarefree products of $r$ distinct primes. Each
nonzero coefficient is $r!$ and $\sum_q|a_q|^2=O_j(P^r)$.
As $d\equiv1\bmod4$, quadratic reciprocity gives $(d/q)=(q/d)$.
For every exceptional kernel the displayed sum has absolute
value $\gg_j P^r$.

[Heath-Brown's quadratic large sieve, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf)
bounds the sum of its squared absolute value over odd squarefree
$d\le40\rho N+9$ by $O_{j,\eta}(N^{1+\eta}P^r)$ for any
$\eta>0$. Hence the number of exceptional kernels is
$O_{j,\eta}(N^{1+\eta}/P^r)$. Since
$P^r\asymp_j N/(\log N)^r$, choosing a smaller $\eta$ absorbs
the logarithm and gives $O_{j,\varepsilon}(N^\varepsilon)$
exceptional kernels in the block for every $\varepsilon>0$.

In particular, at most $O_{j,\varepsilon}(X^\varepsilon)$
inputs through $X$ with squarefree $40n+9$ can fail the
witness bound of the preceding section. More generally, if
$d\ge n^\beta$ for fixed $0\le\beta\le1$, each exceptional
kernel occurs for at most $O(N^{(1-\beta)/2})$ inputs in a
block. The exceptional count in that subclass is therefore
$O_{j,\varepsilon}(X^{(1-\beta)/2+\varepsilon})$. This separates
the scarcity of exceptional characters from repetition of
one character along the sequence $dt^2$.

### Pointwise coverage for small squarefree kernels

Write $40n+9=d t^2$ as above. For any fixed $K>0$ and
$\varepsilon>0$, all sufficiently large $n$ with
$d\le(\log n)^K$ have $\gg_{K,\varepsilon}n^{1/2-\varepsilon}$
distinct witnesses unconditionally.

Use the product band with a fixed $j$ large enough that
$j/(2(j+1))>1/2-\varepsilon$. Its primes are in
$(x,\mu x]$ with $x\asymp_j n^{1/(2(j+1))}$. If $d>1$,
the primitive character $\chi_d=(d/\cdot)$ has conductor $d$,
which is at most $(\log x)^{K+1}$ for large $n$. The
[Siegel–Walfisz theorem in character form](https://personal.science.psu.edu/rcv4/Bombieri.pdf)
gives $o(x)$ for the $\chi_d$-weighted prime sum on this
interval, uniformly in $d$. Removing primes dividing $t$
costs at most $\log t$ in logarithmic weight. Hence
$\gg_j x/\log x$ primes give a nonzero square for $40n+9$.
The same is immediate for $d=1$ by the prime number theorem.
The product and multiplicity argument now gives the claimed
witness bound for every $n$ in the stated class.

There is also a wider range with at most one possible
exceptional kernel per geometric block. For fixed $j$ and
$C>0$, consider $N\le n\le\rho N$ and
$d\le Q=\exp(C\sqrt{\log N})$. In the common prime interval
for the block, $\log x\asymp_j\log N$. The classical
zero-free-region estimate gives a character prime sum
$o(x/\log x)$, uniformly for conductors up to $Q$ after
excluding the possible exceptional real character at that
conductor bound. This is the estimate in
[Equation (2.7) and the preceding Landau–Page discussion](https://link.springer.com/article/10.1007/s40993-017-0083-9).
Landau–Page allows at most one such character, and the
positive squarefree kernel determines its primitive
character uniquely. Therefore all but possibly one kernel
in this range supply enough primes for the same witness
bound throughout the block. The exceptional kernel can vary
between blocks, and the argument gives no pointwise
conclusion for it or for kernels beyond the range.

### Large prime cofactors cannot repeat in the short rough runs

Use the [disjoint smooth bases for rough inputs](../../CANDIDATES.md#a336431-rough-exceptions-require-many-disjoint-prime-cofactor-runs).
For growing $Y$ bounded by a fixed power of $\log n$, the bases
$B=2^a5^b$ in $[\sqrt n/Y,2\sqrt n/Y)$ supply $\Omega(Y\log n)$
distinct indices $0\le k\le\sqrt n/2$ with $m=n-h(k)=Bq$ and
$\gcd(q,10)=1$. If $40n+9$ is a nonresidue at the eligible primes
through $Y$ and there are fewer than two witnesses, every tested
$q$ except at most one is prime by the composite-cofactor argument.

Since $h(k)\le 5n/8$, such a prime satisfies $p>3Y\sqrt n/16$.
If it divides the differences at distinct indices $k,\ell$, it divides
$$
2(h(k)-h(\ell))=(k-\ell)(5(k+\ell)-3).
$$
Both factors are nonzero and have absolute value at most $5\sqrt n+3$,
which is less than $p$ for sufficiently large $Y$. Thus failure
requires $\Omega(Y\log n)$ distinct split primes in
$(3Y\sqrt n/16,Y\sqrt n]$. This interval can still contain that many primes.

### A larger split-prime range with sparse exceptions

The [explicit exponent mesh](../../CANDIDATES.md#a336431-an-explicit-growing-prime-range-from-the-coarse-reflection-band)
gives an almost uniform improvement from a cube-root to a square-root
power of the logarithm. Put
$$
Y=c\left(\frac{\log n}{\log\log n}\right)^{1/2}
$$
for a sufficiently small absolute constant $c>0$. There is a set of
$O(\log\log n)$ integers in $[3,Y]$ such that a qualifying split prime
outside it gives two witnesses. Here qualifying means odd, different
from five, and with $40n+9$ a nonzero square modulo the prime.

Use an odd binary exponent $a$, an even odd-prime exponent $2e$, and
the good reflection band. A hitting exponent $e\le\log n/(8\log p)$
leaves $p^{2e}\le n^{1/4}$, so the binary part of the base has order
at least $n^{1/4}$ and meets the practical-factor bound. Some
$1\le d\le3$ has $\Delta=\|d\log_2 p\|\le1/4$. The positive
multiples $e=jd$ for $j\le\lfloor1/\Delta\rfloor+1$ meet the band,
with $e\le6/\Delta$. For $d\le2$, the integer gap bound gives
$\Delta\gg p^{-2}$, so the exponent fits the budget.

The remaining possibility is $d=3$ and
$\|3\log_2 p\|\ll\log p/\log n$. For the nearest integer $m$
to $3\log_2 p$, exponentiation gives
$$
|p-2^{m/3}|\ll Y\log Y/\log n.
$$
This width tends to zero, so each interval contains at most one
integer for large $n$. There are $O(\log Y)=O(\log\log n)$ possible
$m$. This confines the exceptional split primes to an explicitly
searchable set.

### Odd prime exponents remove one parity of the resonances

Write $\eta=0$ for $p\equiv\pm1\bmod5$ and $\eta=1$ for
$p\equiv\pm2\bmod5$. Allow every positive exponent $b$ in the
base $2^a p^b$. The good reflection band applies whenever
$a+\eta b$ is odd, since then the base is congruent to $2$ or
$3$ modulo five. With $a=1-\eta b+2j$, the admissible phases
of $\log_2 B/2$ are
$$
\frac12 + b\,\frac{\log_2 p-\eta}{2} \pmod 1.
$$
The allowable band still has fixed length greater than $1/4$.
In a remaining resonance $3\log_2 p=m+O(\log p/\log n)$,
if $m-3\eta$ is odd and not divisible by three, the first six
phases are an $o(1)$ perturbation of equally spaced sixths.
If it is odd and divisible by three, then
$\|\log_2 p\|\ll\log p/\log n$ and the earlier $d=1$ bound
covers it. Thus only resonances $m\equiv\eta\bmod2$ need remain
in the exceptional list in the square-root range.

### Rough runs with small ramified primes

The prime-cofactor test can allow $40n+9$ to be zero modulo
some of the small primes. Put $D=40n+9$ and suppose $D$ is
never a nonzero square at an odd prime other than five up
through $Y$. Use the same disjoint-base runs at
$\sqrt n/Y\le B<2\sqrt n/Y$, with $Y$ growing and bounded
by a fixed power of $\log n$. For each retained index write
$m=n-h(k)=Bq$ with $\gcd(q,10)=1$.

If $m$ is nonpractical, the cube-root classification from the
[candidate notes](../../CANDIDATES.md#a336431-cube-root-bases-reduce-failure-to-one-large-prime)
gives $q=up$ with $u<\sqrt m/B\le Y$ and
prime $p>\sigma(Bu)+1$. In particular $p>Bu$, so $p^2>m$.
Every prime $r\mid u$ is
therefore at most $Y$, and
\[
D-(10k-3)^2=40m
\]
shows that $D$ is a square modulo $r$. By hypothesis this
square must be zero, so $r\mid D$ and $10k\equiv3\bmod r$.
For squarefree $D$, the right side has $r$-adic valuation
exactly one: $D$ has valuation one and $(10k-3)^2$ is
divisible by $r^2$. Thus $u$ is a squarefree divisor of the
product of the primes dividing $D$ up through $Y$.

In particular, when $D$ is squarefree and has exactly one such
prime $r$, each failed cofactor is either $p$ or $rp$. The
second possibility can occur only in one residue class of the
run parameter $j$, because $k=k_0+2Bj$ and $r\nmid 20B$.
More generally, with squarefree $D$, at any index avoiding
$10k\equiv3\bmod r$ for every small prime $r\mid D$, every
nonpractical cofactor must be prime. These restrictions retain
the cube-root classification when a nonresidue-only test
would discard the input.

Across all runs, a failed index still requires a prime
$p>\sqrt{3n/8}$ and $p\le n/B\le Y\sqrt n$. Each such prime
accounts for at most two indices: the congruence in $k$ is
quadratic and the interval $[0,\sqrt n/2]$ is shorter than $p$.
Consequently a putative input with fewer than two
representations still requires $\Omega(Y\log n)$ distinct
large primes at which $D$ is a square. At most two of these
primes divide $D$, since three primes greater than $\sqrt{3n/8}$
have product greater than $D$ for large $n$. Thus the same
order of distinct nonzero split primes is required. The
simultaneous cofactor conditions remain open.
