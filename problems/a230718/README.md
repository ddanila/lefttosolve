# A230718 odd-exponent endpoints

[OddPrimePower.lean](OddPrimePower.lean) proves that an odd-exponent
witness above exponent three requires at least two distinct prime
divisors of its right endpoint $N$.

The landed reflection lemma shows that $k+N-1$ divides
$2N^n$ for any odd-exponent witness. If $N=p^a$ for an odd
prime $p$, every divisor of $2N^n$ is $p^j$ or $2p^j$.
There are no such divisors strictly between $N$ and $2N$, so
reflection forces $k=1$. Adding the zero summand then allows
reflection about $N-1$, which is coprime to $N$. This forces
$N-1$ to divide two. The landed short-suffix obstruction excludes
$N=3$. The landed odd-endpoint lemma excludes powers of two.

Lean checked the argument against the odd reflection reduction blob
12ba29ea2ece702b2f0b1de4040011aebb51698a and the dyadic reduction
blob 496f80812edeac7d3716d0825d972db0fc4108f7. Odd composite endpoints
with several prime factors and the remaining even-exponent cases still
require an argument.

The stock checker accepted direct wrappers for the landed odd and even
obstruction lemmas. Earlier exact-path PRs already cover those wrappers.
[Odd obstruction #261628](https://github.com/lefttosolve2/open-math-agents/pull/261628)
and [even obstruction #261634](https://github.com/lefttosolve2/open-math-agents/pull/261634).

For any odd-exponent witness, the start $k$ also satisfies $k\ge 4$
and $\gcd(N,k-1)>1$. If $N$ and $k-1$ were coprime, then $N$ would
be coprime to the reflected divisor $k+N-1$. That divisor could then
only divide two, contrary to its size. This excludes $k=2$, and the
oddness of $N$ excludes $k=3$. The prefix argument above excludes
$k=1$.
