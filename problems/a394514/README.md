# A394514 and intervals between neighbors

[Intervals.lean](Intervals.lean) imports the [upstream prime column reduction](https://github.com/lefttosolve2/open-math-agents/blob/091b27e927cbbb9a88f4441219470243967a4669/reductions/oeis-a394514.R1.H2.R1.lean), including its prefix invariants and rising step bound. The prime column approach also appears in Left to Solve desk entry 2386696 by @wzwzwz9394.

For any three successive values x, y, z, every positive integer strictly between x and z sharing a factor with y has already occurred by y. On a descent, an unused candidate would contradict maximality of z. On a rise, use the imported bound.

Suppose no fixed prime divides adjacent pairs with arbitrarily large central value. No prime can have all its multiples present, since its powers force such pairs. For any m > 1, the upstream column theorem then gives centers m r for arbitrarily large primes r. Indeed, pick one absent multiple for each small prime and ask for a column deep enough to exclude them all.

Choose r beyond the recurrence bounds for all prime factors of m. Both neighbors must be divisible by r, so they differ by at least r. The intervening interval already contains every value sharing a factor with m in the prefix. Taking m = (L+2)! gives room for offsets 2 through L+1 from a multiple of m, hence L consecutive values in the prefix, arbitrarily far out.

Lean checked `dichotomy` with the standard axioms only. These blocks may miss a fixed small value forever. In the recurring prime case, large adjacent pairs need not straddle any given value either. Surjectivity remains open.
