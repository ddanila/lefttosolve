# A400277

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/96838) combines progression claims for real algebraic branches and integer-valued rational polynomials with a semiprime classification. [Proof PR #149403](https://github.com/lefttosolve2/open-math-agents/pull/149403) covers all three clauses, using Vieta descent for semiprimes and transferring the polynomial result to algebraic branches. [Competing proof PR #148045](https://github.com/lefttosolve2/open-math-agents/pull/148045)

For distinct primes p and q, the totient is pq−p−q+1. The semiprime congruence is therefore equivalent to (pq+1) dividing (p+q)²−4, or equivalently dividing (p−q)²−8.

The small-factor cases are elementary. For p=q, the condition implies that p²+1 divides (p+1)²−4, whose residue is 2p−4. This gives p=2 only. For p=2<q, the condition gives that 2q+1 divides q²+4q, so it divides 7 since 4(q²+4q)=(2q+1)(2q+7)−7. Hence q=3. Exact trial division to enumerate primes through 5,000 followed by totient evaluation on every unordered prime pair found only (2,2) and (2,3).
