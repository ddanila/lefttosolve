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
