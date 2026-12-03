# A392505 screening

The [merged reduction #118339](https://github.com/lefttosolve2/open-math-agents/pull/118339) separates entry of arbitrarily large new primes immediately after even terms from surjectivity on odd numbers. The [OEIS entry](https://oeis.org/A392505) distinguishes this sequence from the published EKG permutation by imposing a fresh radical for each adjacent pair.

## First entry of primes

All primes enter the factorization of some term, in increasing order. If the terms involved only finitely many primes, the adjacent product radicals would lie in a finite set of squarefree products, contradicting their pairwise distinctness on the infinite sequence.

More precisely, suppose (x\) precedes a term (y\) introducing a new prime. Let (p\) be the smallest prime divisor of (x\), and (q\) the smallest prime absent from all previous terms. The candidate (pq\) is unused, shares (p\) with (x\), and gives a fresh adjacent radical because that radical contains (q\). Greediness gives (y\le pq\). Meanwhile (y\) has an old prime divisor in common with (x\), of size at least (p\), and a new prime divisor at least (q\). Thus (y\ge pq\), so (y=pq\). This determines the first entry step but leaves open whether (p=2\) occurs for arbitrarily large (q\).

An exact ascending search reproduced the source prefix and computed 5,000 terms, using the least common multiple of the two radicals for the product radical. The least missing positive integer was 2,609. There were 377 first entries after the seed prime, all immediately after even terms. The largest introduced prime was 2,593 at term 4,985, where it entered as 5,186. The experiment does not control later entries or establish odd surjectivity.
