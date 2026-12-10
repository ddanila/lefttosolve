# A108069 factorial-product collisions

The exact R1 parent at blob `bca197938ab8` reduces the upper
bound to R1.H2, which asks for at most four ordered positive
factorial pairs at every argument. R1.H1, the witness, is
already present in the cached upstream tree.

For two distinct sorted pairs with equal product, write them
as (a,b) and (c,d), with b>d. Strict monotonicity of positive
factorials gives a<c. Cancellation gives the exact condition
`(a+1)···c = (d+1)···b`. The upper interval cannot contain
a prime because every factor of the lower product is at most
c≤d. The last upper index b and the cutoff d can thus be
enumerated inside a single prime gap.

For each upper product B, the possible right endpoints c
are divisors of B at most d. Starting at c and dividing
by consecutive decreasing factors either reaches 1 in the
quotient, producing the unique a≥1, or encounters a
nondivisor or exhausts the allowed factors. This enumerates
all collisions without building factorials or scanning the
whole grid of pairs. Any counterexample must appear either
as a sorted pair with at least two collision partners or as
a diagonal pair with enough partners to exceed four ordered
pairs.

Run `python3 problems/a108069/check_blocks.py 10000` from the
repository root. Through index 10,000, the scan considered
56,971 blocks with no prime and found 132 collisions.
Each pair has at most one partner, and every colliding
pair is off the diagonal. Thus all arguments below
`10001!` have at most four representations. The collision
set was independently compared with direct factorial-product
grouping through index 150. The unbounded upper bound
requires control across arbitrary prime gaps.
