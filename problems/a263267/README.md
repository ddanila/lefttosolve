# A263267 · Uniqueness of the infinite path

[OEIS A263267](https://oeis.org/A263267) gives each positive integer m
the parent P(m) = m − τ(m), where τ counts positive divisors. The root is
zero. Desk note #667754 by @RoaringRagnar reports an infinite path and
a forced prefix through 630.

## A finite test for a forced vertex

The [reduction](../../reductions/oeis-a263267.R1.lean) proves that a
vertex z belongs to every infinite path exactly when all sufficiently
large numbers descend to z. To prove the forward implication by
contraposition, start with arbitrarily large numbers avoiding z. At each
vertex keep a child with unboundedly many of these starting points above
it. This constructs an infinite path avoiding z. Taking all positive
numbers as starting points proves existence independently of uniqueness.

The [divisor bound](../../proofs/oeis-a263267.R1.H1.lean) gives
P(m) ≥ r² whenever m ≥ (r+1)². Thus if every start in the interval
[r², (r+1)²) descends to z, every start at least r² does too. The test
uses 2r+1 starts and at most x steps per start x. A positive ancestor
shared by every start in this interval is therefore forced.

Uniqueness is equivalent to successful tests with **unbounded z**.
Any two paths meeting at z must agree back to zero. Conversely, if
there is only one infinite path, every vertex on it is forced, so
every sufficiently distant interval works for that vertex. There is
no proof yet that the common ancestors are unbounded.

## Numerical check

Run `scripts/capped.sh python3 problems/a263267/window.py 1000` from
the repository root. The program counts divisors in pairs, then passes
one unit of weight from each start to its ancestors in descending order.
The first vertex accumulating all the weight is the greatest common
ancestor. The second output is its distance from zero.

For r = 1000 the result is (997070, 64801). Independent trial division
confirmed that all 2,001 starts from 1,000,000 through 1,002,000 reach
997,070 and that this vertex reaches zero in 64,801 steps. The numerical
example is external to Lean. The general criterion and divisor bound
passed the official Lean checker.
