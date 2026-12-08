# The three-prime case without a factor of three

These independent derivations overlap with the stronger
[landed exceptional-prime reduction #81388](https://github.com/lefttosolve2/open-math-agents/pull/81388),
verified at blob `aaf83c2458f2f7f1e5ce31b1d37c58d862f3d7b4`.
That Lean reduction already excludes every three-prime support,
all four-prime supports without three, and four-prime roots with
exponent 1, 2, 3 or 5 at three. It also recovers the exceptional
prime via Euclidean division. The notes and exact checkers below
are independent cross-checks of the overlapping cases. They do
not close either of the landed exceptional-prime obligations.
The redundant exponent-two run was stopped when the stronger
landed proof was found.

This is a proof outline for a subcase of the landed R2.H3
obligation. Suppose $s$ is odd, $3\nmid s$, and $s$ has exactly
three distinct prime divisors. Write $s=p^a q^b r^c$ with
$p<q<r$ and positive exponents. Put
$$
G(p,a)=\frac{\sigma(p^{2a})}{p^{2a}}
      =1+p^{-1}+\cdots+p^{-2a}.
$$
By multiplicativity, the disputed identity is equivalent to
$$
F(a,b,c)=2G(p,a)G(q,b)G(r,c)
          -3-\frac{3}{p^{2a}q^{2b}r^{2c}}=0.
$$
The function $F$ increases with every exponent. Replacing a
geometric sum by its limit $p/(p-1)$ and dropping the last
negative term gives an upper bound.

If $p\ge7$, then $q\ge11$, $r\ge13$, and the product of the
three limits is at most $(7/6)(11/10)(13/12)<3/2$. If $p=5$ and
$q\ge11$, it is at most $(5/4)(11/10)(13/12)<3/2$. Therefore
only $p=5$, $q=7$ remains. The limit bound then requires
$70r>72(r-1)$, so $r<36$.

For $r\in\{11,13,17,19,23\}$, the minimum $F(1,1,1)$ is
positive. Its numerator over $(35r)^2$ is
$$
2\cdot31\cdot57(r^2+r+1)-3((35r)^2+1).
$$
The values in listed order are $25344,25644,22860,19776,10224$.

For $r\in\{29,31\}$, split on $a$. If $a=1$, the upper bound
with $b,c$ tending to infinity is
$$
2\frac{31}{25}\frac{7}{6}\frac r{r-1}-3,
$$
which equals $-1/300$ for $r=29$ and $-23/2250$ for $r=31$.
If $a\ge2$, the lower bound $F(2,1,1)$ is $40248/3679375$ for
$r=29$ and $118884/29430625$ for $r=31$. Thus no exponent
triple in this subcase gives equality.

This leaves the three-prime case containing $3$ and the cases
with four or more distinct prime factors. The rational bounds
above are exact. They have not yet been formalized in Lean.

## Exactly three primes, with a factor of three

Write $s=3^a q^b r^c$ with $3<q<r$ prime and positive
exponents. Set $P=3^{2a}$, $Q=q^{2b}$, $R=r^{2c}$ and $L=3P$.
Multiplying the two geometric-sum denominators gives
$$
(L-1)(qQ-1)(rR-1)=3(PQR+1)(q-1)(r-1).
$$
Equivalently, with $D=L(q+r-1)-qr$, it gives
$$
DQR=(L-1)(qQ+rR-1)+3(q-1)(r-1).
$$
In particular $D>0$.

First $q>L$. If $q<L$, the two-prime contribution alone satisfies
$$
2G(3,a)G(q,b)-3
 =\frac{(L-q)Q-(L-1)}{P(q-1)Q}.
$$
The numerator is
$(L-q)(Q-1)-(q-1)\ge q(q-1)>0$ because $Q\ge q^2$.
Thus the difference is at least $q/(PQ)>3/(PQR)$,
and multiplying the geometric product by $G(r,c)>1$
cannot produce the target equality. Equality $q=L$ is
impossible since $a\ge1$ and $L$ is composite.

Writing $u=q-L$ and $v=r-L$ now gives the sharper range
$$
0<u<v,\qquad uv<L(L-1),
$$
because $D=L(L-1)-uv$. In particular $q<2L$ and
$r\le L+L(L-1)/2<L^2$ since $u\ge2$. Also
$L\equiv3\pmod4$ and $u,v$ are both even, so
$D\equiv2\pmod4$ and $D\ge2$.

In fact the exponent $b$ of the smaller prime greater than
three must equal one. If $b\ge2$, then $Q>L^4$ and $R\ge r^2$.
Dividing the exact identity by $QR$ gives
$$
D<(L-1)q/R+(L-1)r/Q+3qr/(QR)
  <1+1/L+3/L^4<2.
$$
The first bound uses $Lq<r^2$, the second uses $r<L^2$,
and the third uses $q<r$. This contradicts $D\ge2$.

It follows that for each fixed $a$, only the finitely many
prime pairs above need to be tested, and for each pair the
possible power $R$ is determined by
$$
\bigl(Dq^2-(L-1)r\bigr)R
 = (L-1)(q^3-1)+3(q-1)(r-1).
$$
The right side is positive, so a candidate needs a positive
coefficient, an integral quotient, and an exact positive
even power of $r$. The bounds do not yet exclude all $a$.

### The largest prime also has exponent one

With $Q=q^2$, the right side of the equation for $R$ is
$$
(q-1)\bigl((L-1)(q^2+q+1)+3(r-1)\bigr).
$$
Since $r>q$, the factor $q-1$ is coprime to $r$. If $c\ge2$,
then $r^4\mid R$, so $r^4$ divides the bracket. But the
bracket is positive and less than
$r(r^2-r+1)+3r<r^4$, using $L<q<r$. This forces $c=1$.

The original equality now reduces to
$$
(L-1)(q^2+q+1)(r^2+r+1)=Lq^2r^2+3.
$$
Since $9\mid L$, it requires
$(q^2+q+1)(r^2+r+1)\equiv6\pmod9$. For a prime
$p\ne3$, if $p\equiv1\pmod3$ then
$p^2+p+1\equiv3\pmod9$, and if $p\equiv2\pmod3$
then $p^2+p+1\equiv1\pmod3$. Two primes from the
first class give product zero modulo nine, one from
each class gives three, and two from the second class
give a product coprime to three. Every case contradicts
the required residue.

Together with the case without a factor of three, this
excludes every odd square root with exactly three prime
divisors, for all exponents. The unrestricted R2.H3
obligation still includes square roots with four or more
distinct prime divisors.

## Exactly four primes, without a factor of three

Write the ordered primes as $p<q<r<t$. The product of the
four geometric limits is less than $3/2$ if $p\ge7$, since
the largest possible product in that case occurs at
$7,11,13,17$. It is also less than $3/2$ if $p=5$ and
$q\ge17$, by using $5,17,19,23$. Thus $p=5$ and
$q\in\{7,11,13\}$. Since $t>r$, the same limit test gives
$$
\frac54\frac q{q-1}\left(\frac r{r-1}\right)^2>\frac32.
$$
This bounds $r$ for each $q$.

If the lower bound for $2G(5,1)G(q,1)G(r,1)$ exceeds
$3+3/(5qr)^2$, adding the fourth prime only increases
the normalized difference. For $q=7$ and $r=29,31$,
the analogous strict lower bound with exponent two at
$5$ was established above, so only exponent one at $5$
needs to be kept for these pairs. The remaining triples
have a rational upper bound $B<3/2$ for the product of
the first three normalized geometric sums. For equality,
$Bt/(t-1)>3/2$, which bounds $t$ by
$(3/2)/(3/2-B)$.

The [exact interval checker](check-four-primes.py) implements
these bounds. For each of 558 remaining prime supports it
partitions the four positive exponents into boxes. A box is
excluded by evaluating the monotone normalized difference at
its lower endpoint or its upper endpoint, using the exact
geometric limit for any unbounded coordinate. It verifies
1,449 excluded boxes without a finite exponent cutoff on any
accepted box. This excludes the four-prime case without $3$
by exact rational computation. It is not yet a Lean proof.

## Limits of the normalized equation at fixed support size

Write the normalized equation as
$$
2\prod_{p\mid s}G(p,a_p)=3+3/s^2.
$$
Allow an exponent at a retained prime to tend to infinity,
so its factor tends to $p/(p-1)$. Allow a prime itself to
tend to infinity, so its factor tends to one uniformly in
its exponent. In an unbounded sequence $s\to\infty$ with
a fixed number of distinct primes, pass to a subsequence
where each prime, in increasing order, is either constant
or tends to infinity. For each constant prime do the same
with its exponent. Let $n$ be the product of the constant
primes with finite exponents and $I$ the set of constant
primes with exponents tending to infinity. The limiting
equation is
$$
2\sigma(n^2)\prod_{p\in I}p
 =3n^2\prod_{p\in I}(p-1).
$$
The left side has 2-adic valuation one, since $n$ is odd
and the divisor sum of its square is odd. If $I$ is empty
the right side is odd, and if $|I|\ge2$ it is divisible
by four. Thus $I=\{p\}$ with $p\equiv3\pmod4$. Reduction
modulo $p$ forces $p=3$, since $p\nmid n$ and
$p\nmid p-1$. The equation then reduces to $\sigma(n^2)=n^2$,
so $n=1$.

Consequently any unbounded family of solutions with a fixed
number of distinct prime factors has, along the extracted
subsequence, an unbounded exponent of $3$ and every other
prime tending to infinity. In particular there are only
finitely many solutions at each fixed support size when
the exponent of $3$ is bounded, including the case $3\nmid s$.
The interval procedure below makes this finiteness effective.

There is also a uniform scale bound for this remaining
regime. If $3^a$ exactly divides $s$ and $q$ is its smallest
other prime, the two-prime lower-bound computation above
still forces $q>L=3^{2a+1}$, regardless of how many other
primes divide $s$. If there are $m$ other primes, geometric
upper bounds give
$$
(1-1/q)^m<1-1/L.
$$
Bernoulli's inequality yields $q<mL$. Thus the remaining
unbounded regime has its smallest non-three prime between
$L$ and $mL$.


### A terminating exact search with bounded exponent of three

Fix the prime count and either exclude $3$ or fix its exponent.
Consider boxes in which each of the other prime and exponent
coordinates is fixed or is an unbounded tail. Use increasing
prime order to discard inconsistent boxes. For each coordinate
pair $(p,a)$, $G(p,a)$ decreases with $p$ and increases with $a$.
Its limit at $p=\infty$ is one, uniformly in $a$, and at a
fixed prime with $a=\infty$ its limit is $p/(p-1)$. These
give a rational lower and upper bound for the product.
Bound $3/s^2$ separately and subtract the endpoints in
opposite order. Discard a box when the resulting interval
excludes zero; test a singleton directly.

For each remaining box split an open coordinate into its
lowest value and the remaining tail. Cycle through open
coordinates so none can be left unchanged along an infinite
branch. Whenever a coordinate remains open on such a branch
its lower bound tends to infinity. The interval bounds
therefore converge to the same limit, including the case of
an unbounded prime paired with an unbounded exponent.
At least one coordinate diverges, so the limiting equation is
exactly the one above, and is impossible under the bound on
the exponent of $3$. Thus every infinite branch would
eventually be pruned. The tree is finitely branching, so by
König's lemma it is finite. This yields an effective search
for every fixed prime count and bound on the exponent of $3$,
even though the proof gives no useful uniform complexity
estimate.

For exactly four primes including three, the
[box checker](check-four-primes-with-three.py) implements the
search for a prescribed positive exponent of three. It starts
the other primes above $3^{2a+1}$ and enforces their increasing
order in each box. The run with $a=1$ excluded all 118,649
visited boxes. This check is exact and does not impose a
finite cutoff on any of the other prime or exponent axes.

### A modulo-nine filter for any solution divisible by three

Write $s=3^a n$ with $a\ge1$ and $3\nmid n$.
The equation requires
$$
(L-1)\sigma(n^2)=Ln^2+3,\qquad
\sigma(n^2)\equiv -3\pmod L,\qquad L=3^{2a+1}.
$$
In particular $\sigma(n^2)\equiv6\pmod9$.
If every prime of $n$ has exponent one, each prime-square
divisor sum is either three modulo nine or one modulo three.
Their product cannot be six modulo nine. Thus some prime of
$n$ has exponent at least two, at every support size.

More generally, for a prime $p\equiv2\pmod3$, its
even-power divisor sum is one modulo three. For
$p\equiv1\pmod3$, the sum is $2b+1$ modulo three.
Therefore exactly one prime of $n$ has both $p\equiv1\pmod3$
and $b\equiv1\pmod3$. For that prime the binomial expansion
of $p^j=(1+(p-1))^j$ shows
$\sigma(p^{2b})\equiv2b+1\pmod9$. Its exponent is therefore
$1$ or $7$ modulo nine, since the total valuation is one.

The four-prime box checker uses the full residue product
modulo nine. A unit $p$ modulo nine has $p^6=1$ and a
six-term geometric sum divisible by three. Appending
eighteen terms leaves the sum unchanged modulo nine.
Hence the residue table only needs $p\bmod9$ and
$b\bmod9$. Allowing all unit or exponent residues for each
unfixed coordinate gives a safe rejection test. With this
filter the exponent-one run at three visits 116,365 boxes
and again finds no solution.

## A bound on each prime power in a hypothetical solution

Take any prime power $x=p^a$ exactly dividing a solution
and put $n=s/x$. Every proper prime-support subproduct
satisfies $2\sigma(n^2)<3n^2$. The two integers differ by
an odd number. If $2\sigma(n^2)$ were greater, its normalized
ratio would be at least $3+1/n^2$. Adjoining any omitted
odd prime only increases that normalized ratio, whereas
the required right side decreases to at most
$3+3/(9n^2)<3+1/n^2$.

Let $E=3n^2-2\sigma(n^2)>0$. Multiplying the geometric series
identity for $p$ by $p-1$ gives
$$
(3n^2-Ep)x^2=2\sigma(n^2)+3(p-1).
$$
In particular $x^2$ divides the positive right side, and
$Ep<3n^2$. For $n\ge6$ this forces $x<2n$. Indeed
$x^2-3x+3<3n^2$, because $p\le x$ and
$2\sigma(n^2)<3n^2$. If $x\ge2n$ then the left side is
at least $4n^2-6n+3>3n^2$.

For $p\ne3$, the same divisibility forces
$v_p(2\sigma(n^2)-3)=1$, since $x^2$ is divisible by $p^2$
and $3p$ has valuation one. For $p=3$, the stronger
congruence $\sigma(n^2)\equiv-3\pmod{3^{2a+1}}$
gives $v_3(2\sigma(n^2)-3)=2$. These bounds apply to
each full prime power separately, including the largest
prime factor, but they do not independently bound the
number of prime factors.

## Bounding the next prime from a strict abundancy deficit

For a proper initial prime-support subproduct $n$ of a
hypothetical solution, define
$$
\epsilon=1-\frac{2\sigma(n^2)}{3n^2}>0.
$$
If the smallest remaining prime is $p$ and there are $m$
remaining primes, the geometric limits bound their product
by $(p/(p-1))^m$. To reach the target one needs
$(1-1/p)^m<1-\epsilon$. Bernoulli's inequality yields
$p<m/\epsilon$. This remains valid with any positive
verified lower bound for $\epsilon$.

In the four-prime case containing $3$, take the first two
primes to be $3$ and $q$, with $L=3^{2a+1}$ and $q>L$.
The bound $G(q,b)<q/(q-1)$ gives
$$
\epsilon>\frac{q-L}{L(q-1)}.
$$
Consequently the third prime satisfies
$r<2L(q-1)/(q-L)$ uniformly in all other exponents.
Together with $L<q<3L$, this bounds the first two non-three
primes by explicit functions of $a$. To bound the fourth
prime without fixing the exponents at $q,r$, one can compute
a uniform gap below three for those two axes using exact
intervals. A limiting normalized prefix equal to three is
impossible for fixed $a$: two infinite exponents contradict
the parity valuation, one infinite exponent at $q$ or $r$
contradicts reduction modulo that prime, and no infinite
exponent contradicts parity. Thus the positive gap can be
certified in finitely many exponent boxes.

### The last prime is determined by the complementary divisor

Fix a proper complementary divisor $n>1$ and write
$A=2\sigma(n^2)/n^2$. If appending a new odd prime $t$
can solve the equation, the prefix argument gives $A<3$.
For any exponent at $t$, the normalized difference lies
between
$$
F_1(t)=A(1+1/t+1/t^2)-3-3/(n^2t^2)
\quad\text{and}\quad
F_\infty(t)=A\,t/(t-1)-3.
$$
The upper bound is strict and decreases with $t$. Moreover
$$
F_1(t)-F_\infty(t+1)
 =\frac{2\sigma(n^2)-3}{n^2t^2}>0.
$$
So equality requires $F_\infty(t)>0$ but
$F_\infty(t+1)<0$. Hence $t$ is the largest integer
strictly below $3n^2/E$, where $E=3n^2-2\sigma(n^2)$.
The candidate is $(3n^2-1)\mathbin{//}E$, using integer division.
Once it is fixed, the prime-power balance identity gives
the unique candidate for its even power. This removes
both last-factor axes from any box with a fixed prefix.
