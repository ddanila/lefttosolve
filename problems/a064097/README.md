# Prime-chain divisibility in A064097

For a chain of primes $q_j=2^j(q+1)-1$ with $0\le j<L$, let $p$ be
an odd prime for which $2$ generates the nonzero residues modulo $p$.
If $p$ fails to divide $q+1$, some exponent $j<p-1$ makes $2^j$ the
inverse of $q+1$ modulo $p$. Then $p$ divides $q_j$. If the chain
starts above $p$, one full period is enough for a contradiction.
Otherwise a second full period supplies a second, strictly larger
multiple of $p$, so both terms cannot be prime.

[PrimeChain.lean](PrimeChain.lean) checks both cases and proves that
the product of any finite set of eligible moduli divides $q+1$.
For example, a 50-term chain starting above 51 forces divisibility by
$3\cdot5\cdot11\cdot13\cdot19\cdot29\cdot37=43{,}730{,}115$.

The remaining A064097 step needs a bound on chain length in terms of
the available logarithmic reserve at the start. The divisibility
bound alone supplies no bound on that reserve.
