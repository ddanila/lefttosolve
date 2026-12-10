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

## Restrictions on three sorted representations

Suppose three sorted pairs have the same product. In order of
increasing smaller index, write them as `(a_i,b_i)` for i=1,2,3.
Then `a_1<a_2<a_3≤b_3<b_2<b_1`. Put
`u_i=a_(i+1)−a_i` and `v_i=b_i−b_(i+1)` for i=1,2.
Taking logarithms of each block identity gives
`u_i/v_i = log(G_i)/log(g_i)`, where G_i and g_i are the
geometric means of the upper and lower blocks. The means
satisfy `G_1>G_2>g_2>g_1>1), so
`u_1/v_1 > u_2/v_2 > 1`. In particular
`v_2*u_1 ≥ v_1*u_2+1`. The two required lower block lengths
cannot be bounded independently.

For any prime p with `p≥v_1+v_2`, at least one of the lower
lengths must be smaller than p. Otherwise each lower block
contains a multiple of p, forcing a multiple of p into
each upper block. The combined upper interval is too short
to contain two multiples. For a prime power M one can apply
the same test when both lower products' valuations, at least
`v_p(u_i!)`, exceed the maximum valuation of their respective
upper blocks avoiding multiples of M.

For example, consider `v_1=v_2=2`. The strict ratio inequality
forces `u_1≥4` and `u_2≥3`. Write the combined upper interval
as y through y+3. Both lower products are divisible by 3, so
the two multiples of 3 in that interval have to be its
endpoints, giving `3 | y`. The higher upper pair must contain
a multiple of 8 because `v₂(u_1!)≥3` and the pair has only
one even entry. The lower upper pair then has valuation
exactly one. Its lower match must be a triple, since four
consecutive integers have valuation at least three. If x is
the middle of that triple, x is even with `x≡2 (mod 4)), and
`x(x²−1)=y(y+1)`. The upper multiple of 8 must be y+2 or
y+3, so the necessary congruence is `y≡6 or 21 (mod 24)`.
This leaves a specific integral-point equation for the
two-block-length-two case.
