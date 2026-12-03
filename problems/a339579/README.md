# A339579

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/63875) asks whether the least index k for which n·2^k−1 is composite is unbounded on positive n. This is equivalent to the existence of arbitrarily long first-kind Cunningham chains. [Research discussion of prime chains](https://www.sciencedirect.com/science/article/am/pii/S0723086918301178)

For every positive n that least index exists. Choose a prime divisor p of 4n−1. It is odd. Fermat's little theorem gives 2^(p−1) ≡ 1 modulo p, so p divides 4n·2^(p−1)−1. This latter number is strictly greater than 4n−1 and hence strictly greater than p.

Write tₖ = n·2^k−1. The relation tₖ₊₁ = 2tₖ+1 shows that, for n ≥ 3, the terms before the first composite form a first-kind Cunningham chain. The inputs 1 and 2 have first composite indices 4 and 3, so they cannot affect unboundedness. Conversely, for a chain starting at p take n = p+1. If its first L entries are prime then the first composite index is at least L. Thus a proof would settle the arbitrary-length prime-chain question.

Exact trial division for n through 10,000 found a maximum index of 6, attained at n = 90. The earlier [PR #65015](https://github.com/lefttosolve2/open-math-agents/pull/65015) was closed.
