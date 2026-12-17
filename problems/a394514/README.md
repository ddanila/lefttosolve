# A394514 and intervals between neighbors

[Intervals.lean](Intervals.lean) imports the [upstream prime column reduction](https://github.com/lefttosolve2/open-math-agents/blob/091b27e927cbbb9a88f4441219470243967a4669/reductions/oeis-a394514.R1.H2.R1.lean), including its prefix invariants and rising step bound. The prime column approach also appears in Left to Solve desk entry 2386696 by @wzwzwz9394.

For any three successive values x, y, z, every positive integer strictly between x and z sharing a factor with y has already occurred by y. On a descent, an unused candidate would contradict maximality of z. On a rise, use the imported bound.

Suppose no fixed prime divides adjacent pairs with arbitrarily large central value. No prime can have all its multiples present, since its powers force such pairs. For any m > 1, the upstream column theorem then gives centers m r for arbitrarily large primes r. Indeed, pick one absent multiple for each small prime and ask for a column deep enough to exclude them all.

Choose r beyond the recurrence bounds for all prime factors of m. Both neighbors must be divisible by r, so they differ by at least r. The intervening interval already contains every value sharing a factor with m in the prefix. Taking m = (L+2)! gives room for offsets 2 through L+1 from a multiple of m, hence L consecutive values in the prefix, arbitrarily far out.

Lean checked `dichotomy` with the standard axioms only. These blocks may miss a fixed small value forever. In the recurring prime case, large adjacent pairs need not straddle any given value either. Surjectivity remains open.

## Arbitrarily deep local minima

The Lean theorem `deep_valleys` proves a stronger consequence of the
absence of a recurring prime. For every fixed m > 1, every natural C
and every threshold L, some center y = mr with r prime above L has
both neighbors strictly greater than Cy.

First, `smooth_bound` says only finitely many terms can have all prime
factors at most T, for each fixed T. Every center above 2 shares a
prime with its successor. If all those primes are at most T, take the
maximum of their finitely many recurrence bounds.

Now choose a center as in `wide`, with r large enough to exceed the
smooth bound for T = Cm² + m + 1 and also exceed m. Both neighbors
are multiples of r. Write u for the smaller one. Every multiple of m
strictly between u and u+r has already occurred.

If u ≤ Cmr, take q to be the largest power of m strictly below r.
Then m divides q and r ≤ mq. Put j = ⌊u/q⌋ + 1. We get

    u < qj ≤ u + q < u + r,       j ≤ Cm² + 1.

Thus qj has already occurred, yet all its prime factors are at most T
and qj exceeds u ≥ r. This contradicts the smooth bound.

Lean checked both `deep_valleys` and the earlier `dichotomy` with
only propext, Classical.choice and Quot.sound. The argument leaves
open how to exclude arbitrarily large neighbor ratios and how to
handle a recurring prime.
