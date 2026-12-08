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
