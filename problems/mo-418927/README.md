# MO 418927 with bounded prime support and exponents

For each fixed pair of bounds $r,E$, only finitely many
$n$ with at most $r$ distinct prime factors and exponents
at most $E$ satisfy $\varphi(n)\mid\sigma(n)$. The proof
gives a finite search with explicit pruning.

For each prime power $p^a$ in $n$,
\[
1<\frac{\sigma(p^a)}{\varphi(p^a)}
=\frac{p^2-p^{1-a}}{(p-1)^2}
<\left(\frac p{p-1}\right)^2.
\]
Build the support in increasing prime order, choosing each
exponent as its prime is selected. Suppose the selected
part contributes the rational quotient $C$ and the remaining
nonempty part has at most $k$ distinct primes. If its smallest
prime is $p$, its full quotient lies strictly between $C$
and $C(p/(p-1))^{2k}$. An integer strictly above $C$ is
at least $\lfloor C\rfloor+1$. Thus it is safe to stop trying
larger primes as soon as the upper bound is at most that
integer. The upper bound decreases to $C$, so this cutoff
is reached after finitely many primes at every node.
There are at most $E$ exponent choices per branch and
depth at most $r$. Test the exact quotient at each node
to account for supports that end there.

For squarefree numbers the factor is exactly $(p+1)/(p-1)$,
so one can use the sharper upper bound
$C((p+1)/(p-1))^k$ and allow equality at the cutoff.
The exact search found 2, 4, 9 and 28 solutions with
respectively one, two, three and four prime factors.
The largest in those four classes were respectively
$3,35,1045,140335$. An independent divisor and totient
sieve through $140335$ confirmed these counts.

Thus an infinite family with bounded prime support size
would need unbounded exponents. The unrestricted problem
remains open.

## Complete classification with at most two prime factors

With at most two distinct primes in the support, the solutions
are
\[
1,2,3,6,12,14,15,35,56,
\qquad 2^a(2^{a+2}-1)\ \text{for }a\ge3
\ \text{when }2^{a+2}-1\text{ is prime}.
\]
Thus infinitude in this support range is equivalent to
infinitude of Mersenne primes. The open
[two-prime reduction #154344](https://github.com/lefttosolve2/open-math-agents/pull/154344)
already addresses the relation to Mersenne primes.

Write $R_p(a)=\sigma(p^a)/\varphi(p^a)$. For one prime the bounds
$R_2(a)\in[3,4)$, $R_3(a)\in[2,9/4)$, and
$1<R_p(a)<2$ for $p\ge5$ give only $2,3$, using strict
monotonicity in $a$ for the first two primes.

For two primes $p<q$ with $q\ge11$, the interval bounds
exclude $p\ge5$ because the quotient is strictly between 1
and 2. They exclude $p=3$ because it is strictly between
2 and 3. For $p=2$, exponent $a=1$ gives a quotient
strictly between 3 and 4. For $a\ge2$ the only possible
integer is 4, since the quotient is greater than 3 and
less than $4(11/10)^2<5$.

The equation $R_2(a)R_q(b)=4$ gives
\[
(2^{a+1}-1)(q^{b+1}-1)
 = 2^{a+1}q^{b-1}(q-1)^2.
\]
If $b\ge2$, reduction modulo $q$ yields
$q\mid 2^{a+1}-1$, so $q\le 2^{a+1}-1$.
But the equation with $b=1$ holds precisely at
$q=2^{a+2}-1$, and $R_q(1)=(q+1)/(q-1)$ decreases strictly
with $q$. Hence $R_2(a)R_q(b)\ge R_2(a)R_q(1)>4$ for
$q\le 2^{a+1}-1$. This forces $b=1$ and gives exactly the
displayed Mersenne family.

For the six pairs with $q\le7$, write
$U_p=p^2/(p-1)^2$. Exact rational arithmetic shows that each
interval $[R_p(20)R_q(20),U_pU_q)$ contains no integer, so at
least one exponent is at most 19. For each of its 19 possible
values and each integer $k$ from
$\lceil R_p(a)R_q(1)\rceil$ through
$\lceil R_p(a)U_q\rceil-1$, test whether
\[
(U_q-k/R_p(a))(q-1)^2
\]
is the reciprocal of a nonnegative integral power of $q$.
Also exchange the primes to allow the other exponent to be
the bounded one. This exact test gives the table below.

| Prime pair | Solutions |
| --- | --- |
| 2, 3 | 6, 12 |
| 2, 5 | None |
| 2, 7 | 14, 56 |
| 3, 5 | 15 |
| 3, 7 | None |
| 5, 7 | 35 |

## A fixed multiplier, one growing exponent and one growing prime

Fix $M$ and a prime $p\nmid M$. Consider solutions of the
form $Mp^a q^b$ along a sequence with $a\to\infty$ and a
prime $q\nmid Mp$ tending to infinity. Put
\[
K=\frac{\sigma(M)}{\varphi(M)}\frac{p^2}{(p-1)^2}.
\]
The quotient for the sequence tends to $K$, since the
$q^b$ factor lies between 1 and $(q/(q-1))^2$ uniformly
in $b$. As the full quotient is integral, $K$ is an
integer and the quotient eventually equals $K$.

Set $T=p^{a+1}$. The factor from $Mp^a$ equals
$K(1-1/T)$, so equality of the full quotient to $K$ is
equivalent to
\[
(T-1)(q^{b+1}-1)=Tq^{b-1}(q-1)^2.
\]
If $b\ge2$, reduction modulo $q$ implies $q\mid T-1$.
But at $b=1$ the unique real solution for $q>1$ is
$q=2T-1$. The factor $(q+1)/(q-1)$ decreases strictly
with $q$, while the prime-power factor increases with $b$.
Thus $q\le T-1$ and $b\ge2$ would give a full quotient
strictly greater than $K$. It follows that eventually
$b=1$ and $q=2p^{a+1}-1$. Conversely, if $K$ is integral
and $2p^{a+1}-1$ is prime and coprime to $M$, substituting
this prime with exponent one gives quotient $K$.

For example, $M=7$, $p=3$ gives $K=3$. The exponents
$a=1,2,6,7$ give respectively the primes $17,53,4373,13121$
and the solutions $357,3339,22315419,200869389$. For
$M=62$, $p=5$ the same criterion gives $K=5$. These families
still require a prime of the specified form. They do
not cover sequences with several growing exponents or
several growing primes.

## Two growing exponents with a simple third prime

If both repeated prime exponents and the third prime grow
along a three-prime solution family, its limiting quotient
is $(pq/((p-1)(q-1)))^2$, where $p<q$ are the two fixed
primes. An integer that is a rational square has an integer
square root, so $(p-1)(q-1)\mid pq$. Neither $p$ nor $q$
can divide $p-1$, which forces $p=2$. Then $q-1\mid 2$,
so $q=3$ and the eventual quotient is 9.

For $n=2^a3^b\ell$ with $\ell>3$ prime and $a,b\ge1$,
the quotient equals 9 exactly for $n=30,264,61344$.
Put $\alpha=a+1$, $\beta=b+1$, $A=2^\alpha$, $B=3^\beta$
and $D=A+B-1$. The quotient equation becomes
\[
\ell+1=\frac{2AB}{D}.
\]
Thus $D=2^i3^j$ with $i\le\alpha+1$ and $j\le\beta$.
Elementary lifting of exponents gives
$2^{v_2(3^\beta-1)}\le4\beta$ and
$3^{v_3(2^\alpha-1)}\le3\alpha$.

- If $i<\alpha$ and $j<\beta$, the valuations of $D$
  are those of $B-1$ at 2 and $A-1$ at 3. Thus
  $D\le12\alpha\beta$. For $m=\max(\alpha,\beta)$
  this gives $2^m\le12m^2$, hence $m\le10$.
- If $i\ge\alpha$, then $A\mid B-1$. We cannot also
  have $j\ge\beta$, since that would give $B\mid A-1$.
  Hence $B\le D\le6\alpha2^\alpha$ and
  $\beta\ge2^{\alpha-2}$. For $\alpha\ge5$ the inequality
  $3^{2^{\alpha-2}}>6\alpha2^\alpha$ gives a contradiction.
  Thus $\alpha\le4$ and $B\le384$, so $\beta\le5$.
- If $j\ge\beta$, then $B\mid A-1$ and $i<\alpha$.
  Hence $A\le D\le4\beta3^\beta$ and
  $\alpha\ge3^{\beta-1}$. For $\beta\ge3$ the inequality
  $2^{3^{\beta-1}}>4\beta3^\beta$ gives a contradiction.
  Thus $\beta\le2$ and $A\le72$, so $\alpha\le6$.

The three exponential inequalities follow from their
first stated index and the increasing ratio of the two
sides. Testing the 81 pairs $2\le\alpha,\beta\le10$ in
the formula for $\ell$ gives the prime cases
$(\alpha,\beta,\ell)=(2,2,5),(4,2,11),(6,4,71)$.
So no infinite family of this type has a third prime
of exponent one. The argument below treats all higher exponents.

### Higher exponents at the third prime

In fact $2^a3^b\ell^c$ with $\ell>3$ prime and $a,b\ge1$
cannot have quotient 9 for any $c\ge2$. With
$A=2^\alpha$, $B=3^\beta$ as above, the equation is
\[
(A-1)(B-1)(\ell^{c+1}-1)
 = AB\ell^{c-1}(\ell-1)^2.
\]

For $c=2$ cancel one factor $\ell-1$. The sum
$\ell^2+\ell+1$ is odd and has 3-adic valuation at most
one, as is seen by reducing modulo 9. Taking valuations
at 2 gives $v_2(3^\beta-1)\ge\alpha+2$ and hence
$2^\alpha\le\beta$. Taking valuations at 3 gives
$\beta\le1+v_3(2^\alpha-1)\le2+v_3(\alpha)$. For
$\alpha\ge2$ these bounds are incompatible.

For $c\ge3$ let $U=\min(A,B)$ and $V=\max(A,B)$. The
required factor $R_\ell(c)$ is $UV/((U-1)(V-1))$.
Since $R_\ell(c)>R_\ell(1)=(\ell+1)/(\ell-1)$, we get
\[
\ell>\frac{2UV}{U+V-1}-1\ge U.
\]
Also $\ell<2U$. For $\ell\ge2U$ the upper bound
$(\ell/(\ell-1))^2$ on $R_\ell(c)$ is at most
$(2U/(2U-1))^2<U/(U-1)$, below the required factor.

The original equation implies
$\ell^{c-1}\mid(U-1)(V-1)$. Since $\ell>U$, it follows
that $V\ge \ell^{c-1}+1>(U+1)^2$. Substituting this
bound into the lower bound on $\ell$ gives
$\ell>2U-3$. The only odd integer in this range below
$2U$ is $2U-1$. For that value
$R_\ell(1)=U/(U-1)$, so solving the quotient equation
for $V$ gives
\[
V=\frac{\ell^{c+1}-1}{\ell^{c-1}-1}
 =\ell^2+\frac{\ell^2-1}{\ell^{c-1}-1}.
\]
For $c\ge4$ the final fraction lies strictly between
zero and one. For $c=3$ we obtain $V=\ell^2+1$.
This even number is 2 modulo 8, so it is neither an odd
power of three nor a power of two with exponent at least
two.

Together with the exponent-one enumeration, this gives
all quotient-9 solutions on support $\{2,3,\ell\}$ for
$\ell>3$. It excludes a three-prime infinite family in
which the two fixed prime exponents and the third prime
all tend to infinity.

## Two growing odd primes

If exactly one fixed prime exponent and both other primes
grow in a three-prime solution family, its limiting quotient
is $(p/(p-1))^2$. Integrality forces the fixed prime $p=2$
and the eventual quotient is 4. Set $A=2^{a+1}$ and write
$n=2^a q^b r^c$ with odd primes $q<r$. The quotient equation
takes the form
\[
R_q(b)R_r(c)=A/(A-1).
\]
Since $R_r(c)>1$ and $R_q(b)\ge(q+1)/(q-1)$, this forces
$q>2A-1$. Also $q<4A$, since for $q\ge4A$ the product is
less than $(q/(q-1))^4<A/(A-1)$.

A second bound is $r+1<q^2$. Indeed, $q\ge2A+1$, so
\[
\frac{A}{A-1}\left(\frac{q-1}{q}\right)^2
 \ge \frac{(q-1)^3}{(q-3)q^2}
 >1+\frac{3}{q^2}.
\]
Yet if $r\ge q^2-1$ then
$R_r(c)<(1+1/(q^2-2))^2<1+3/q^2$ for $q\ge 11$.
This contradicts the quotient equation using the upper
bound $(q/(q-1))^2$ on $R_q(b)$.

If $c\ge2$, the quotient equation in integral form gives
$r^{c-1}\mid \sigma(q^b)$, since $r>A-1$ and $r$ does not
divide $\sigma(r^c)$. Because
$r^b\ge(q+2)^b>\sigma(q^b)$, we get $c\le b$.
In particular $b=1$ implies $c=1$.

If $c=1$ and $b\ge2$, the same argument gives
$q^{b-1}\mid r+1$, so $r+1<q^2$ forces $b=2$.
Write $r+1=tq$ in the quotient equation and cancel $q$.
It becomes
\[
(A-1)(q^2+q+1)t=A(q-1)^2(tq-2).
\]
Reducing modulo $A$ gives $A\mid t$, because $q^2+q+1$
is odd. Since $t<q<4A$, write $t=uA$ with $u\in\{1,2,3\}$.
After canceling $A$, reduction modulo $q$ gives
$q\mid u(A-1)+2$. The cases $u=1,2$ give a positive
value smaller than $q$. The case $u=3$ gives $q=3A-1$,
which violates $t<q$. Thus a simple factor at either
growing prime forces both exponents to be one.

For $b=c=1$ the remaining equation is
\[
(q-(2A-1))(r-(2A-1))=4A(A-1).
\]
This reduces that case to testing divisor pairs for each
power of two $A$. If both exponents exceed one, we have
$c\le b$, and at least one of $b,c$ is odd because the
integral quotient equation requires
$A\mid\sigma(q^b)\sigma(r^c)$. The existence of infinite
families in these remaining ranges is open.

### Exact divisor search when both odd exponents are one

Write $A=2^\alpha$ and let $u,v$ be positive divisors with
$uv=A(A-1)$. The exponent-one solutions are exactly the
unordered pairs of primes
\[
q=2A-1+2u,\qquad r=2A-1+2v.
\]
There is no repeated-prime case in this formula: $A(A-1)$
is not a square for $\alpha\ge2$, since $A-1\equiv3\bmod4$
and $\gcd(A,A-1)=1$. For a fixed $\alpha$, enumerate the
divisors $d$ of $A-1$ and the indices $0\le i\le\alpha$,
then take $u=2^i d$, $v=A(A-1)/u$. Retain only $u<v$.

Exact trial division gave the following counts. For each
retained pair the quotient was checked by multiplying its
three prime-power factors.

| $\alpha$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Prime pairs | 1 | 4 | 2 | 1 | 4 | 0 | 3 | 4 | 2 | 6 | 14 | 0 | 3 | 7 | 4 |

For the divisor $u=1$, the primes must be
$2^{\alpha+1}+1$ and $2^{2\alpha+1}-1$. The first can be
prime only if $\alpha+1$ is a power of two, since an odd
factor of the exponent gives a geometric factorization.
For example, $\alpha=15$ gives $(65537,2147483647)$.
For $u=A$, the candidates are the twin pair $4A-3,4A-1$,
of which the larger must be a Mersenne prime.
Neither specialization establishes infinitude.

## The possible fixed prime-power multipliers on three-prime supports

In the one-growing-exponent and one-growing-prime case,
take $M=r^e$ for a fixed prime $r\ne p$. The integer limit
required above is
\[
K=\frac{p^2(r^{e+1}-1)}
        {(p-1)^2r^{e-1}(r-1)^2}.
\]
The numerator is coprime to $r$, so $e=1$.
Then integrality of $p^2(r+1)/((p-1)^2(r-1))$ forces
$r-1\mid 2p^2$ by $\gcd(r-1,r+1)\mid2$.

For $p=2$, the only possible $r$ are 3 and 5, which
give $K=8$ and $K=6$. For odd $p$, the case $r=2$
gives $K=3p^2/(p-1)^2$, which cannot be integral.
If $r$ is odd, $r-1$ is even and divides $2p^2$, so
it is $2$, $2p$ or $2p^2$.

- For $r-1=2$ we have $p\ge5$ and
  $K=2p^2/(p-1)^2$, which is not integral since
  $(p-1)^2$ is coprime to $p$ and exceeds 2.
- For $r-1=2p$ we have $K=p(p+1)/(p-1)^2$.
  This is 3 at $p=3$ and lies strictly between 1 and 2
  for $p\ge5$.
- For $r-1=2p^2$ we have $K=(p^2+1)/(p-1)^2$.
  This is $5/2$ at $p=3$ and lies strictly between
  1 and 2 for $p\ge5$.

Hence the only possible pairs $(p,r)$ are $(2,3)$,
$(2,5)$ and $(3,7)$. In each case the moving prime is
eventually simple and equals $2p^{a+1}-1$, by the
previous argument.

Consequently any infinite sequence of distinct solutions
with exactly three prime factors in its support has a
subsequence in one of two ranges. Either it belongs
to one of these three explicit prime families, or it
has a growing power of two and two growing odd primes
with quotient 4. To see the exhaustion, take a subsequence
on which each prime, and each exponent of a fixed prime,
is constant or tends to infinity. Fixed support gives
only finitely many solutions. If every fixed exponent is
constant, the quotient approaches a rational limit
strictly from above, which excludes eventual integrality.
The case with one growing prime and both fixed exponents
growing was excluded in the quotient-9 argument above.

### Uniform exponent bounds when both odd primes repeat

For a quotient-4 solution in the same range, assume
$b,c\ge2$ and recall $c\le b$, $A-1<q/2$ and $r<q^2$.
The integer
\[
H=(A-1)q^2r^2-A(q-1)^2(r-1)^2
\]
is positive. Dividing by $(A-1)q^2r^2$ and using the
quotient equation gives
\[
0<H<(A-1)\bigl(r^2q^{1-b}+q^2r^{1-c}\bigr)
 <\tfrac12\bigl(q^{6-b}+q^{4-c}\bigr).
\]
Thus $c\ge4$ implies $b\le5$, and in particular $c\le5$.
Also $q^{b-1}\mid\sigma(r^c)<2r^c<q^{2c+1}$, so
$b\le2c+1$.

If $c$ is even, $\sigma(r^c)$ is odd, so $b$ must be odd
and the 2-adic valuation of $\sigma(q^b)$ is at least
$\alpha+4$, where $A=2^\alpha$. For odd $b$ the valuation
equals $v_2(q+1)+v_2(b+1)-1$. Since $q+1\le4A$, this
forces $v_2(b+1)\ge3$, hence $b\ge7$. This contradicts
$b\le5$ for both $c=2$ and $c=4$.

If $c=5$, then $b=5$. The divisibility
$r^4\mid\sigma(q^5)<2q^5$ yields $r^2<\sqrt2\,q^{5/2}$.
Using this in the first upper bound on $H$, and using
$r>q$, gives $H<(\sqrt2/2)q^{-1/2}+1/(2q)<1$,
again impossible. The only remaining possibilities are
therefore $c=3$ and $3\le b\le7$.

There is also a short test for an individual $A,q,b$.
Put $T=A/((A-1)R_q(b))$. If $T\le1$ it cannot equal
$R_r(c)$. Otherwise the lower and upper bounds on
$R_r(c)$ require
\[
1+\frac{2}{T-1}\le r<1+\frac{1}{\sqrt T-1}.
\]
This interval has width $1/(\sqrt T+1)<1/2$, so only the
ceiling of its lower endpoint can be a candidate. Its
upper endpoint can be tested using the exact rational
inequality $T<(r/(r-1))^2$. An exact search using the
weaker bounds $2\le b\le11$ and $2\le c\le\min(b,5)$
checked 820,210 triples $(\alpha,q,b)$ for
$2\le\alpha\le18$ and found no solutions with both odd
primes repeated. The argument below excludes them for all $\alpha$.

### The repeated odd primes are impossible

In the remaining case $c=3$ and $3\le b\le7$, use
\[
q^{b-1}\mid \sigma(r^3)=(r+1)(r^2+1).
\]
The two factors have greatest common divisor dividing 2.
Since $r+1<q^2\le q^{b-1}$, the full power $q^{b-1}$
must divide $r^2+1$. As $r^2+1<q^4$, this leaves only
$b=3$ or $b=4$.

If $b=3$, then $r^2\mid \sigma(q^3)=(q+1)(q^2+1)$.
Again the two factors have greatest common divisor
dividing 2. Neither is large enough to contain $r^2$,
since $r>q$ are distinct odd primes.

If $b=4$, put $K=\sigma(q^4)/r^2$, which is a positive
integer by $r^2\mid\sigma(q^4)$. From $q^3\mid r^2+1$
we have $r^2\ge q^3-1$, so $K<2q^4/(q^3-1)<3q$.
But modulo $q^3$,
\[
-K\equiv Kr^2=\sigma(q^4)\equiv1+q+q^2.
\]
The least nonnegative residue of $K$ would therefore
be $q^3-q^2-q-1>3q$, a contradiction.

Thus every quotient-4 solution in the two-growing-primes
range has both odd primes simple. The divisor-pair equation
is an exact characterization in that range. The existence
of infinitely many powers of two producing a prime pair
is still unresolved.

## An upper bound for the unrestricted counting function

Let $B(X)$ count the positive integers $n\le X$ with
$\varphi(n)\mid\sigma(n)$. Then
\[
B(X)\le X\exp\!\left[-\left(\frac1{\sqrt2}+o(1)\right)
                \sqrt{\log X\,\log\log X}\right].
\]
The bound does not assume any bound on the number of primes
or their exponents.

Let $y$ exceed a sufficiently large constant times
$(\log X)^2$. If the largest prime $p$ of a solution
exceeds $y$, write $n=mp^a$ with $p\nmid m$. Then
$m\le X/y$. For each $m$ put $C=\sigma(m)/\varphi(m)$.
Uniformly for $m\le X$, we have $C=O((\log X)^2)$.
For primes up to $\log X$, bound the product of
$(p/(p-1))^2$ by the telescoping product over all
integers in that range. For larger primes dividing $m$,
each factor is $1+O(1/\log X)$ and there are at most
$\log X/\log 2$ of them.

With this $m$ fixed, the integral quotient $k=C R_p(a)$
lies in $(C,C(y/(y-1))^2)$, an interval of length less
than one. Thus there is at most one possible $k$.
For its value $T=k/C>1$, the bounds on $R_p(a)$ force
\[
1+\frac{2}{T-1}\le p<1+\frac{1}{\sqrt T-1}.
\]
The interval has width less than $1/2$, so it determines
at most one prime. Strict monotonicity of $R_p(a)$ then
allows at most one exponent. Consequently there are at
most $X/y$ solutions whose largest prime exceeds $y$,
including solutions for which that prime has exponent
greater than one.

The remaining inputs give
$B(X)\le \Psi(X,y)+X/y$, where $\Psi$ counts integers
with all prime factors at most $y$. Take
$\log y=\sqrt{\log X\log\log X/2}$ and
$u=\log X/\log y$. In this range the uniform
[Hildebrand–Tenenbaum smooth-number estimates](https://tenenb.perso.math.cnrs.fr/PPP/Survey_friables.pdf)
give $\Psi(X,y)\le X\exp(-(1+o(1))u\log u)$.
Here $u\log u=(1+o(1))\log y$, which gives the displayed
bound. This establishes density zero but leaves
infinitude open.

## The largest prime power is bounded by the cofactor

Let $n=mp^a$ be a solution with largest prime $p$, where
$p\nmid m$. Write $C=\sigma(m)/\varphi(m)$, and let
$\delta=\varphi(m)(\lfloor C\rfloor+1)-\sigma(m)$.
This is the positive integer gap to the next integral
quotient after normalizing by $\varphi(m)$. Since
$C R_p(a)>C$ is an integer,
\[
\delta\le \sigma(m)(R_p(a)-1).
\]
For $a=1$ this gives
\[
p-1\le 2\sigma(m)/\delta.
\]
For general $a$ and $p>2$, the strict inequality
\[
R_p(a)-1<\frac{2p-1}{(p-1)^2}
\]
gives $p-1<3\sigma(m)/\delta$. In particular the
cofactor must be at least of order
$p/(\log\log(3p))$ by the usual maximal-order bound
$\sigma(m)=O(m\log\log(3m))$: when $m<p$, use
$\log\log(3m)\le\log\log(3p)$, and when $m\ge p$ the
claim holds directly. Equivalently, every solution
with $p>2$ satisfies $p^{a+1}=O(n\log\log(3n))$.

The case $m=1$ is covered directly by the prime-power
classification. For larger cofactors, the residue
$\delta$ can sharpen the bound individually. Thus the
search for a largest prime power can discard candidates
whose primes are too large relative to their cofactors,
before solving the exact ratio equation.

## Exact enumeration by the largest-prime cofactor

For $n=mp$ with $p$ its largest prime and $p\nmid m$,
put $S=\sigma(m)$ and $F=\varphi(m)$. The defining
equation is $S(p+1)=kF(p-1)$ for some integer $k$.
Thus every candidate comes from a positive divisor
$g\mid 2S$ satisfying
\[
g\equiv-S\pmod F,\qquad p=1+\frac{2S}{g}.
\]
Conversely every such $g$ giving a prime greater than
all prime factors of $m$ gives a solution $mp$.
This replaces a search through all possible largest
primes by a divisor enumeration for each cofactor.

If the largest prime has exponent $a\ge2$, then
$p^{a-1}\mid S$, since $p^{a-1}\mid\varphi(n)$ and
$p\nmid\sigma(p^a)$. Factor $S$ and test its prime
divisors greater than those of $m$, with exponents
$2\le a\le1+v_p(S)$. If $p\ge5$ is repeated, at
least one smaller prime is repeated as well. A
squarefree cofactor has $S=\prod_{q\mid m}(q+1)$,
whose factors are all strictly below $p$.

The two branches of this cofactor search recovered all
247 solutions through 200,000 from an independent divisor
and totient sieve. The only one in that range with a
repeated largest prime was $27000=2^3 3^3 5^3$, with
quotient 13.

## Repeated largest primes when all exponents are at most three

Suppose $n$ is a solution, its largest prime $p\ge5$ has
exponent $a\in\{2,3\}$, and every prime exponent of $n$ is
at most three. Then $p^{a-1}\mid \sigma(n/p^a)$.
For a smaller prime $q$, a first power contributes $q+1<p$.
A square can contribute $p$ only through
$q^2+q+1$, in which case $q$ has order three modulo $p$.
A cube can contribute $p$ only through
$\sigma(q^3)=(q+1)(q^2+1)$, in which case $q$ has order
four modulo $p$. Both quadratic factors are less than $p^2$,
so each contributing smaller prime supplies exactly one copy
of $p$.

It follows that a repeated largest prime cannot be
$11\bmod12$. If $p\equiv5\bmod12$ and $p>5$, the order-four
roots come in the pair $q,p-q$, with at most one odd member.
The even member can be prime only if it is $2$, which would
force $p\mid 2^2+1$. Hence such a largest prime can occur
squared, subject to the other divisibility conditions, but
cannot occur cubed. If $p\equiv7\bmod12$ is cubed, both
order-three roots must be smaller primes and must occur squared.
Their representatives sum to $p-1$. In particular $p=7$
cannot be cubed, since its two representatives are $2,4$.

An independent full sieve through $10^8$ found 2,428 solutions,
of which only $27000$ has a repeated largest prime. The sieve
accumulates $\sigma(m)$ by adding every divisor to its multiples,
computes $\varphi(m)$ by subtracting $\varphi(m)/p$ at each
prime's multiples, and records the last prime visited for each
integer. The same run reproduced the earlier count of 247 through
200,000. These finite counts leave the unrestricted question open.

## Counting solutions with a repeated largest prime

For a fixed integer $r\ge1$, let $B_r(X)$ count the solutions
$n\le X$ whose largest prime has exponent at least $r$. Then
$$
B_r(X)\le
X\exp\!\left[-\left(\sqrt{r/2}+o(1)\right)
                   \sqrt{\log X\,\log\log X}\right].
$$
In particular, the constant for repeated largest primes is $1$.

Use the same cofactor uniqueness argument as in the unrestricted
bound. For $p>y$, with $y$ larger than a sufficiently large
constant times $(\log X)^2$, each fixed cofactor $m$ determines
at most one integral quotient, one possible largest prime, and
one exponent. Restricting to exponents at least $r$ forces
$m\le X/y^r$. The solutions with $p\le y$ are $y$-smooth. Thus
$$
B_r(X)\le\Psi(X,y)+X/y^r.
$$
Write $L=\log X$ and choose $\log y=\sqrt{L\log L/(2r)}$.
For fixed $r$, this lies in the same smooth-number range as
the unrestricted bound. With $u=L/\log y$ we have
$\log u=(1/2+o(1))\log L$, so
$u\log u=(1+o(1))r\log y$. Applying the smooth-number
estimate above gives the claimed constant.

This is an absolute upper bound and does not establish that
repeated largest primes form a vanishing fraction of the
solutions. A lower bound of comparable size for the unrestricted
count would be needed for that comparison.

## Appending prime powers to solutions cannot produce an infinite chain

Suppose both $m$ and $mp^a$ are solutions, with $p$ larger than
every prime factor of $m$. Put $C=\sigma(m)/\varphi(m)$.
Since $C$ and $CR_p(a)$ are integers and $R_p(a)>1$, we have
$1\le C(R_p(a)-1)$. The bound for $R_p(a)$ above gives
$p-1<3C$ for odd $p$. In this case the normalized quotient gap
is one, regardless of the cofactor.

There is an absolute upper bound on $p$ in this situation.
For $p\ge7$, put $M=\lfloor p/6\rfloor$. All primes $q$ of the
cofactor except $2,3$ have $q=6j\pm1$ with $1\le j\le M$.
Using $\log(q/(q-1))\le 1/(q-1)$ and bounding the factors for
$2,3$ by $9$ gives
$$
\log(C/9)
 \le 2\sum_{j=1}^M\left(\frac1{6j-2}+\frac1{6j}\right)
 \le \frac23(1+\log M)+\frac13.
$$
For the last inequality, use
$1/(6j-2)-1/(6j)\le1/(12j^2)$ and
$\sum_{j\ge1}j^{-2}<2$. Hence
$C\le9e(p/6)^{2/3}<8p^{2/3}$.
Together these inequalities force $p<15625$, since
$p-1\ge24p^{2/3}$ for $p\ge25^3$.

Consequently any chain of solutions formed by appending powers
of new primes, without increasing the exponents of existing
primes, has finite length. Each step that sets a new largest
prime can only use a prime below $15625$. Appending smaller
primes can then use only finitely many distinct primes as well.
This rules out an inductive construction that stays within
the solutions at every such step. The argument leaves open
constructions that change existing exponents or first pass
through nonsolutions.

### The exact extension test rules out repeated new largest primes

For the same extension step, write
$$
U_p=\prod_{q<p,\ q\ {\rm prime}}\left(\frac{q}{q-1}\right)^2,
\qquad
D_{p,a}=\frac{\varphi(p^a)}
                  {\gcd(\varphi(p^a),\sigma(p^a))}.
$$
For $p>2$ the cofactor quotient satisfies $C<U_p$, including
when $m=1$. The extension requires $D_{p,a}\mid C$ and therefore
$D_{p,a}<U_p$. Since $p\nmid \sigma(p^a)$, one also has
$p^{a-1}\le D_{p,a}$. This makes the exact rational test finite:
visit each prime $3\le p<15625$, start at $a=1$, and stop that
prime when $p^{a-1}\ge U_p$. Update $U_p$ for the next prime
by multiplication by $(p/(p-1))^2$.

The test gives $p\le167$ for a simple extension. The only
surviving case with $a\ge2$ is $(p,a)=(7,2)$, with
$D_{7,2}=14$ and $U_7=225/16$. This case requires $C=14$
and all of $2,3,5$ in the cofactor, since omitting any one
makes the product bound less than $14$.

To check the last case, the cofactor exponents would have
to satisfy
$$
\prod_{q\in\{2,3,5\}}(1-q^{-a_q-1})=224/225.
$$
The following finite recursion returns no exponent tuple.
For a remaining prime set $S$ and target $t<1$, use
$1-\prod(1-u_q)\le\sum u_q$ to pick a prime $q$ with
$q^{-a_q-1}\ge(1-t)/|S|$. Try each prime and each positive
exponent satisfying that bound. Divide $t$ by its selected
factor and recurse on $S\setminus\{q\}$. An empty set
succeeds exactly at target $1$, and a nonempty set rejects
targets at least $1$. All comparisons were evaluated as exact
fractions.

For $p=2$, the earlier prime-power classification gives only
the simple extension from $m=1$. Thus if a solution remains
a solution after removing its entire largest prime power,
that prime occurs to the first power and is at most $167$.
This restriction is on the one-step relation. The example
$27000$ has a repeated largest prime and its cofactor after
removal fails the divisibility test.

## Divisibility chains require superpolynomial support growth

Let $n_0\mid n_1\mid n_2\mid\cdots$ be a strict chain of
solutions, and write $r_j=\omega(n_j)$ for the number of
distinct prime factors. For every fixed $A>0$, such a chain
satisfies $r_j/j^A\to\infty$. In particular, bounded additions
of new primes per step cannot sustain a chain, even if a step
also raises existing exponents.

Each prime-power quotient $R_p(a)$ strictly increases with its
exponent and is greater than one at the first positive exponent.
The integral quotients on the chain therefore increase by at
least one at each step. The quotient at index $j$ is at least
$j+1$.

For an elementary upper bound in terms of support, fix any
$\varepsilon>0$. Choose a squarefree product $W$ of initial
primes with $\delta=\varphi(W)/W<\varepsilon/4$. Such products
have $\delta\to0$: the reciprocal finite Euler product for primes
through $z$ is at least the harmonic sum through $z$, by expanding
the geometric factors. There are at most $\delta x+W$ integers
up to $x$ coprime to $W$, by counting complete residue blocks.
Thus the $i$-th prime factor $q_i$ outside $W$ satisfies
$q_i\ge(i-W)/\delta$. For all sufficiently large $i$,
depending only on $W$, we have $q_i-1\ge i/(2\delta)$.
Bound the primes dividing $W$ and the finitely many initial
factors by a constant. Then the logarithm of the remaining
quotient is at most
$$
2\sum_i \frac1{q_i-1}
 \le 4\delta\log(1+r_j)+O_W(1).
$$
Consequently the quotient is $O_\varepsilon((1+r_j)^\varepsilon)$.
Comparison with $j+1$, choosing $\varepsilon<1/A$, proves the
support growth condition. The argument does not decide whether
a chain with that growth exists.
