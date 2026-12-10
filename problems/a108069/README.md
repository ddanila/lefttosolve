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

For an upper block of length v with product B, the matching
lower block has length u>v because its factors are all
smaller. Every block of length u has product divisible by u!,
so the search for u starts at v+1 and stops at the first
failure of this divisibility. For any surviving u, its product
is strictly increasing in its last endpoint c. Binary search
checks for equality on the interval from the larger of u+1
and the largest prime factor of B through d. This enumerates
all collisions without building factorials or scanning the
whole grid of pairs. Any counterexample would require a
sorted pair with at least two collision partners.

Run `python3 problems/a108069/check_blocks.py 250000` from the
repository root. Through index 250,000, the scan considered
2,173,539 blocks with no prime and found 597 collisions.
Each pair has at most one partner, and every colliding pair
is off the diagonal. Thus all arguments below `250001!`
have at most four representations. The collision set was
independently compared with direct factorial-product grouping
through index 250. The unbounded upper bound requires control
across arbitrary prime gaps.

## Restrictions on three sorted representations

Suppose three sorted pairs have the same product. In order of
increasing smaller index, write them as `(a_i,b_i)` for i=1,2,3.
Then `a_1<a_2<a_3≤b_3<b_2<b_1`. Put
`u_i=a_(i+1)−a_i` and `v_i=b_i−b_(i+1)` for i=1,2.
Taking logarithms of each block identity gives
`u_i/v_i = log(G_i)/log(g_i)`, where G_i and g_i are the
geometric means of the upper and lower blocks. The means
satisfy `G_1>G_2>g_2>g_1>1`, so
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
the middle of that triple, x is even with `x≡2 (mod 4)`, and
`x(x²−1)=y(y+1)`. The upper multiple of 8 must be y+2 or
y+3, so the necessary congruence is `y≡6 or 21 (mod 24)`.
Mordell's full solution of this equation gives only y=2 and
y=14 for positive products, neither in the required residue
classes. Thus the case of two blocks of length two is excluded
with no bound on the indices.
[Mordell, 1963](https://msp.org/pjm/1963/13-4/pjm-v13-n4-p26-s.pdf)

## The four-representation bound for prime gaps through six

Let P be the largest prime divisor of a represented argument
greater than one, and Q the next prime. Every larger factorial
index lies in `[P,Q−1]`. The checked R2.H1 and R2.H2 exclude
triples with either upper block of length one. Thus if
`Q−P≤6`, the only possible pairs of upper lengths are
(2,2), (3,2) and (2,3).

A product of four consecutive positive integers starting at w
is `A²−1` for `A=w(w+3)+1`. It lies strictly between
`(A−1)A` and `A(A+1)`, so a match between lengths two and
four is impossible. Also, when the upper lengths sum to five,
the prime obstruction with p=5 gives `min(u_1,u_2)≤4`.

- For (3,2), the ratio inequality gives `u_1≥5`, so
  `u_2∈{3,4}`. Length four is impossible by the square
  identity. By Mordell, the lower upper pair must then be
  2,3 or 14,15. The first is too far left to match a disjoint
  lower triple. The second puts 17 in the higher upper
  triple, violating the absence of primes.
- For (2,3), if `u_2≥5`, then `u_1≥4` by the strict
  ratio inequality and `u_1≤4` by the prime obstruction.
  That again gives the impossible lengths two and four.
  So `u_2=4`. Boyd and Kisilevsky's classification leaves
  the lower upper triple starting at 2, 4 or 55. The first
  two overlap their matching blocks of length four. The
  last puts the prime 59 in the higher upper pair.

Together with the exclusion of (2,2), these cases establish
the bound of four ordered representations whenever the gap
following P is at most six. Larger prime gaps remain.
[Boyd and Kisilevsky, 1972](https://msp.org/pjm/1972/40-1/pjm-v40-n1-p04-p.pdf)

## Restrictions for a prime gap of eight

For `v_2=2` and `v_1∈{4,5}`, the ratio inequality gives
`u_1≥7`, and the prime obstruction at 7 gives `u_2≤6`.
The two-factor product cannot match lengths four, five or
six by the square identity, Pintér's Theorem 1.1 and
MacLeod–Barrodale's Theorem 7, respectively. If it matches
length three, Mordell leaves just the upper pair 2,3 or
14,15. The former overlaps its lower triple, and the latter
puts 17 into the higher upper block. This excludes both
patterns, conditional on Pintér's preprint classification for
length five.
[MacLeod and Barrodale](https://doi.org/10.4153/CMB-1970-052-8)
[Pintér, arXiv preprint](https://arxiv.org/abs/2612.14525)

For `v_1=v_2=3`, the ratio inequality gives `u_1>u_2≥4`.
If `u_2≥6`, both lower products are divisible by 9. Each
upper triple has exactly one multiple of 3, so each would
then contain a multiple of 9, an impossibility in six
consecutive entries. If `u_2=4`, the Boyd–Kisilevsky
classification again leaves only lower upper triples
starting at 2, 4 or 55. The first two overlap, and the
last forces the prime 59 into the higher upper triple.
Thus `u_2=5`. Both lower products are divisible by 5,
so the only possible multiples of 5 in the combined
upper interval are its endpoints. This leaves an equal
product of lengths three and five in which the triple
starts at a multiple of 5.

### A valuation obstruction for lengths two and four

For `(v_1,v_2)=(2,4)`, if `u_1≤6` then the known
classifications leave `u_1=3`. The higher upper pair must
therefore be 2,3 or 14,15. The first is too far left to be
preceded by an upper block of length four, and the second
has primes in the four preceding positions.

If `u_1≥7`, then `u_2≤6` by the prime obstruction at 7.
By the length inequality `u_2≥5`, and Pintér's Theorem 1.2
excludes length five since its only solution with length
four uses overlapping blocks. This leaves `u_2=6`.
The high pair contains only one even number, so its
valuation of at least `v₂(7!)=4` forces a multiple of 16.
The lower upper block has length four and valuation of
at least `v₂(6!)=4`. Without a multiple of 8 its
valuation is at most three, because its two even entries
contribute at most two and one. The combined interval
contains only six consecutive numbers and cannot contain
two distinct multiples of 8. This excludes (2,4).
[Pintér, arXiv preprint](https://arxiv.org/abs/2612.14525)

### Further restrictions on the seven-entry interval

For `(v_1,v_2)=(2,5)`, the case `u_1≤6` again forces
`u_1=3`. The higher upper pair 2,3 is too far left and
14,15 has a prime in the five preceding positions.
Thus `u_1≥7` and the obstruction at 7 gives `u_2=6`.
The higher pair contains a multiple t of 16. If it is
(t,t+1), the preceding five entries have valuation
three, too small for a block of length six. Hence it is
(t−1,t) and the remaining equality matches the five
entries t−6 through t−2 to a block of length six.

For `(v_1,v_2)=(4,3)`, if `u_2≥6` then the strict
ratio inequality gives `u_1≥9`, so the prime obstruction
at 7 forces `u_2=6`. MacLeod and Barrodale's Theorem 4
then fixes the lower upper triple at 8,9,10, putting
the prime 11 in the higher upper block. If `u_2=4`,
Boyd and Kisilevsky leave the same three starts as above,
and the only disjoint one starts at 55, putting 59 in
the higher upper block. Thus only `u_2=5` remains.
[MacLeod and Barrodale](https://doi.org/10.4153/CMB-1970-052-8)

The outstanding upper length patterns for a gap of eight
are (2,5), (3,3), (3,4) and (4,3).

## Finiteness of exceptions at gap eight

In the outstanding pattern `(v_1,v_2)=(3,4)), Pintér's
classification of lengths four and five excludes `u_2=5`
by disjointness. Thus `u_2≥6`, and the ratio inequality
gives `u_1≥5`. If `u_1≥6`, both upper blocks must have
valuation at least four. A block of length three or four
avoiding multiples of 8 has valuation at most three,
so each must contain a multiple of 8. The combined
interval has only seven entries. Hence `u_1=5` and the
higher upper block gives an equality of lengths three
and five.

Every remaining pattern therefore includes an equality
between disjoint blocks of lengths three and five, or
between lengths five and six. Hajdu and Tijdeman's
Theorem 10.1 gives finiteness for such block pairs because
the smaller length does not divide twice the larger one.
A fixed matching pair pins down one of the larger factorial
indices. Consequently the largest prime divisor P belongs
to a finite set. For fixed P, all indices are bounded by
the next prime, so only finitely many represented arguments
can be exceptions. This proves eventual validity at gap
eight, using the classifications cited above. The theorem
does not give a list of the relevant integral points or
a cutoff ready for verification.
[Hajdu and Tijdeman, Theorem 10.1](https://doi.org/10.1112/jlms.12746)

## Effective bound for growing prime gaps

The block-ratio inequality gives an elementary cutoff for
a gap bound G≥2. Let p be the least prime at least G,
put `C=p−1`, `K=2CG+1`, and `D=16(K+G)^4`. No
triple with upper span at most G and maximum index
`B=b_1≥2D^C` is possible.

First, the prime obstruction gives `min(u_1,u_2)≤C`.
All upper entries exceed B/2. Whichever lower block
has length at most C, its identity forces the last
lower index of that block to be at least
`R=(B/2)^(1/C)≥D`. In particular `a_3≥R`.

If `u_1≤C`, then `u_2<CG) by the strict ratio inequality
and the fact that `v_2/v_1≤G`. Otherwise `u_2≤C`, and
`a_2≥R−C`. If `u_1≥K`, the last K factors in its
lower block are each at least `R−C−K≥R/2≥B^(1/(2C))`.
Here `R≥D≥2(C+K)` gives the first comparison and
`R≥9` gives the second. Their product would exceed
`B^G`, whereas the matching upper product is at most
`B^G`. Thus in either case both lower lengths are at
most K.

The lower entries of both blocks lie between
`a_3−2K` and `a_3`. Let `r_i=u_i/v_i` and use the
geometric means defined above. Then
`r_1−r_2 = (log(G_1/G_2)+r_2 log(g_2/g_1))/log(g_1)`.
The upper logarithm is at most `G/(B−G)` and the lower
one is at most `2K/(a_3−2K)` by `log(1+t)≤t`.
With `log(g_1)>1/2` and `r_2≤K`, these bounds give
`r_1−r_2≤(4G+8K²)/D<1/G²`. Indeed
`(4G+8K²)*G²≤12(K+G)^4<D`.
But `r_1−r_2≥1/(v_1*v_2)≥1/G²` by strict ordering
and integrality.

If Q−P≤G for the largest prime divisor P and its successor
Q, all larger indices lie in `[P,Q−1]`, so any three
representations have upper span at most G and maximum
index at least P. Thus `P≥2D^C` suffices.

This also gives a criterion without fixing G in advance.
Bertrand's postulate gives `C<2G`, so `K+G≤5G²` and
`D≤10000G^8`. For G≥2 this gives
`log(2D^C)<45G log G`. Therefore the four-representation
bound holds whenever `45G log G≤log P`, with G=Q−P.
In particular gaps up to `log P/(45 log log P)` are
covered for sufficiently large P. Larger gaps remain.

## Collision-free region near the diagonal

Let P be the largest prime divisor of a represented argument,
Q=P+G the next prime, and let L≥2 be a lower bound for all its
smaller factorial indices. There is at most one sorted
representation if
`G*(Q−L) ≤ L log L`.
Indeed, a collision gives an upper block of length v<G
and a lower block of length u>v. Every upper factor is
less than Q and every lower factor is greater than L.
Equality of the block products would then require
`L^(v+1) < Q^v`, giving
`log L < v log(Q/L) ≤ G*(Q−L)/L`, a contradiction.
For an argument n, one sufficient condition for the index
bound is `n≥(Q−1)!*L!`, since each larger factorial
index is at most Q−1.

In particular, suppose the argument is divisible by P².
Bertrand's postulate gives Q<2P, so neither factorial
can contribute more than one factor of P. Both indices
are therefore at least P. Taking L=P shows there are
at most two ordered representations whenever
`G²≤P log P`.

The number of primes P up to X that can escape this
last criterion is `O(sqrt(X/log X))). In a dyadic
interval [Y,2Y] the gaps telescope to at most 4Y
by Bertrand's postulate, and each escaping gap is
larger than `sqrt(Y log Y)`. Summing the resulting
bound over dyadic intervals gives the estimate. The
argument leaves open collisions with much smaller
second indices, including the general case where
the argument is divisible by P exactly once.

## An infinite family with exactly four representations

For integers a≥1 and k≥2, let
`b=(a+1)(a+2)···(a+k)`. Then
`a!*b! = (a+k)!*(b−1)!`. Both resulting sorted pairs are
strictly off the diagonal: the last two factors alone give
`b≥(a+k−1)(a+k)>a+k+1`.

Any third sorted representation would make a triple with an
upper block of length one, since the two known larger
indices are consecutive and the larger index uniquely
determines the smaller one. The landed R2.H1 and R2.H2
exclude that triple. If both upper blocks had length one,
they would each equal a product of at least two consecutive
integers and would therefore be even, impossible for
consecutive integers. Thus there are exactly four ordered
representations for every argument in this family.

The parameters (a,k) give distinct arguments, because the
two sorted pairs recover a and a+k. The number of arguments
from this family whose largest index is at most M is
`sqrt(M)+O(M^(1/3) log M)`. For k=2 the condition
`(a+1)(a+2)≤M` gives `sqrt(M)+O(1)` choices. For k≥3,
each factor is greater than a, so `a<M^(1/k)≤M^(1/3)`,
and each factor is at least two, so `k≤log₂ M`.

This settles exact attainment at infinitely many arguments.
The unresolved upper bound concerns triples with both
upper block lengths at least two.
