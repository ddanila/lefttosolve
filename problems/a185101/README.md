# A185101 distinct noncomposite sums

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/131022)
allows at most three distinct summands from 1 and the primes, as in
[OEIS](https://oeis.org/A185101).

For even `n ≥ 8`, the target is exactly the disjunction of four tests:

- `n-1` is prime, giving `1 + (n-1)`.
- `n-3` is prime, giving `1 + 2 + (n-3)`.
- `n` is a sum of two distinct odd primes.
- `n-2` is a sum of two distinct odd primes, to which 2 is added.

Indeed, there is only one even summand available, namely 2. An even sum
above 2 must contain exactly two odd summands, with or without 2. If one
odd summand is 1, the other is the prime in one of the first two tests.
Otherwise both odd summands are distinct primes. In particular, when
both `n-1` and `n-3` are composite, the claim requires a distinct
Goldbach pair at one of two adjacent even targets. The ternary Goldbach
theorem for odd inputs does not supply that pair.

An exact sieve found a distinct odd-prime pair for every even integer
from 8 through 1,000,000. For each even integer, the scan tested primes
strictly below its half against the sieved primality of the complementary
summand. Adding 1 to the pair for `n-1` handles all odd integers from 9
through 999,999. The integers 1 through 7 have direct representations
using the same allowed summands. This verifies the merged statement
through 1,000,000. The unbounded even disjunction remains open.
