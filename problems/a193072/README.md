# A193072 outside-prime condition

The Lean theorem `squarefree_outside_prime` proves the outside-prime
condition in `oeis-a193072.R2.H2` for every squarefree input (N>1).
If the reduced numerator of σ(N²)/N² is prime, some prime divides σ(N²)
and does not divide N². The theorem `outside_prime_of_three_exponent_le_seven`
also covers inputs whose positive prime exponents are all congruent to
1 modulo 3 and whose exponent at 3 is at most 7.

For each prime p in the support of N, the exponent condition makes
p²+p+1 divide the corresponding local factor of σ(N²). If every prime
divisor of σ(N²) were in the support, the support would therefore be
closed under taking prime divisors of p²+p+1. Such a divisor is either
3 or is 1 modulo 3 by the multiplicative order of p modulo that prime.
In the latter case its own local factor is divisible by 3. Thus 3
belongs to the support, and closure forces the chain
3 → 13 → 61 → 97 → 3169. When the exponent at 3 is 1, each of the four primes after 3 contributes
a factor of 3 to σ(N²). At most two factors of 3 can cancel against N²,
so the reduced numerator would be divisible by 9, contradicting primality.

The theorem `outside_prime_of_three_exponent_one` localizes the
hypotheses for this case. It requires the exponent at 3 to be 1 and
the exponent congruence only for supported primes among 13, 61, 97
and 3169. Every other prime can have an arbitrary positive exponent.

When the exponent at 3 is 4, the local divisor sum for 3⁸ also forces
757 into the support. Closure gives the additional chain
757 → 14713 → 19 → 127 → 5419 → 313. All six primes contribute
a factor of 3, making ten contributions in total. At most eight
can cancel against N², leaving the same contradiction.

When the exponent at 3 is 7, the local divisor sum for 3¹⁴ forces
4561 into the support. Closure gives the chains
4561 → 7 → 19 → 127 → 5419 → 313 → 181 and
4561 → 37 → 67 → 31 → 331, and also forces 439 from 4561.
Together with the four primes on the original chain, these are
sixteen distinct primes congruent to 1 modulo 3. At most fourteen of
their contributions can cancel against N², again leaving a factor of 9.

## Necessary conditions for mixed exponents

For any prime reduced numerator, `three_contributor_count_le` bounds
the number of supported primes for which both the prime and its
exponent are 1 modulo 3 by twice the exponent at 3 plus one.

The stronger bound `three_contributor_weight_le` sums
v₃(2e+1) over every supported prime congruent to 1 modulo 3,
where e is its exponent in N. Lifting the exponent gives that exact
valuation for the corresponding geometric sum in σ(N²). The other
prime residues contribute zero because their odd-length sums are 1
modulo 3. Thus `three_valuation_sigma_sq` identifies the weighted sum
with the full 3-adic valuation of σ(N²). The weighted
sum is at most twice the exponent at 3 plus one. For example, an
exponent of 4 at a prime congruent to 1 contributes two factors of 3.

For any odd prime q, `odd_prime_contributor_weight_le` gives a
lower bound on v_q(σ(N²)) by summing v_q(2e+1) over supported primes
congruent to 1 modulo q. The reduced numerator retains exactly
the excess over 2v_q(N), truncated at zero. If the bound already
exceeds 2v_q(N), then `reduced_numerator_eq_of_odd_prime_weight`
forces the prime numerator to equal q. In particular, two different
odd primes cannot both exceed their cancellation budgets when the
numerator is prime.

If 3 does not divide the input and the support is closed under prime
divisors of the divisor sum, `closed_three_free_local_divisor` shows
that every prime factor of p²+p+1 for a supported p with exponent
1 modulo 3 must be a supported prime of residue 1 with exponent
different from 1 modulo 3. Consequently, `three_free_outside_prime`
gives an outside prime whenever some exponent is 1 modulo 3 and every
supported prime of residue 1 has exponent 1 modulo 3.

## Exact modular test for local factors

For a prime q and a local length k, `prime_dvd_geometric_sum_iff`
characterizes divisibility of the geometric sum by q. If the base is
1 modulo q, the condition is q dividing k. Otherwise it is the
multiplicative order of the base modulo q dividing k. For positive k,
a zero base cannot satisfy this second condition.

For odd q, `odd_prime_valuation_geometric_sum` gives the exact
valuation of the sum. When the base p is 1 modulo q the weight is
v_q(k). When p has nontrivial order d dividing k, the weight is
v_q(p^d−1) + v_q(k). In all other cases the weight is zero.

Consequently, a prime divisor q of a local sum requires its length to
share a nontrivial divisor with q(q−1). If every local length
2v_p(N)+1 is coprime to q(q−1) for every q dividing N,
`sigma_sq_coprime_of_local_lengths` proves that σ(N²) is coprime to N.
Every prime divisor of σ(N²) then lies outside the input.

Summing the exact local formula computes the valuation of σ(N²)
at any odd prime. The theorem `odd_prime_valuation_reduced_numerator`
then subtracts the valuation of N², truncating at zero. When the
reduced numerator is prime, `outside_prime_iff_reduced_numerator_not_dvd`
shows it is the only possible outside prime. The unresolved case is
therefore a prime reduced numerator that also divides N.

## A necessary order condition for closed support

For every local sum of base and length greater than one,
`geometric_sum_exists_excess` finds a prime whose valuation exceeds
its valuation in the length. Otherwise the sum would divide its
length, contrary to its size. For an odd input with closed support,
such a prime must belong to the support and have nontrivial order
for the base, with that order dividing the local length. Thus
`outside_prime_of_no_nontrivial_order` proves H2 for any odd input
with even one supported base lacking such a supported prime.
This proof does not use primality of the reduced numerator.

For each prime ℓ dividing a local length, the shorter geometric sum
of length ℓ divides the full local sum. Applying the same argument
to that shorter sum forces a supported prime modulo which the base
has order exactly ℓ. Distinct ℓ require distinct supported primes,
and none can equal the base. Thus if any local length has at least
as many distinct prime factors as N does, an outside prime exists.
In particular, for two-prime inputs it suffices that one local length
have at least two distinct prime factors.

The same conclusion holds for every positive prime power ℓʲ
dividing the local length. Apply the valuation argument to the
length-ℓ sum with base p raised to ℓʲ⁻¹. Its required nontrivial
order forces the original base to have order exactly ℓʲ. Thus a
prime's multiplicity in a local length is at most the number of
other supported primes. For a two-prime input, this and the
distinct-factor bound force both local lengths to be prime under
closed support.

### All divisors of the local length

The Lean file proves the odd-length Bang–Zsigmondy case for bases
at least 3. A cyclotomic prime divisor that fails to give the exact
order must be the largest prime divisor of the index and occur
only once. The lower bound on the cyclotomic value rules out that
prime as its only factor. The proof uses the cyclotomic evaluation
and lifting-the-exponent lemmas in Mathlib.

Consequently, under closed support each divisor d > 1 of a local
length requires a different supported prime modulo which its base
has order d. Thus the number of divisors of each local length is at
most the number of distinct prime factors of N. In particular,
three-prime inputs with a local length other than a prime or prime
square must have an outside prime.

The exact-order witness for the full length k is at least 2k+1.
So if the largest supported prime p has local length k ≥ p/2,
an outside prime exists, with no restriction on the factorization
of k and no primality hypothesis on the reduced numerator.

More generally, draw an edge from each supported base to any
supported prime for which the order is nontrivial and divides the
local length. Closed support forces a directed cycle in this finite
graph. The theorem `outside_prime_of_local_order_rank` therefore
certifies an outside prime whenever a natural-number rank strictly
increases along each edge.

An order edge p → q with order d has 2d dividing q−1, because
d is odd and q is odd. Thus the primes themselves give an increasing
rank whenever every nontrivial divisor d of each local length at p
satisfies 2d ≥ p. In particular, this covers inputs whose local
lengths are all prime and each is at least half its base.

A sufficient condition is that one supported base p have local
length coprime to r−1 for each other supported prime r. Indeed, any
nontrivial order modulo r divides r−1 as well as the local length.
In particular, this covers odd inputs for which all but at most one
supported prime are one greater than a power of two. This includes
two-prime supports containing 3, 5, 17, 257, or 65537, with arbitrary
exponents.

The theorem `outside_prime_of_prime_power_local_length` gives another
case. Let one local length be a power of a prime ℓ absent from N.
If every supported prime congruent to 1 modulo ℓ has local length
divisible by ℓ, an outside prime exists. Closed support would force
a nontrivial order that is a power of ℓ and hence a supported prime
r congruent to 1 modulo ℓ. The local sum at r would then force ℓ
into the support.

## Full two-prime case

For an odd input with exactly two prime factors p and q,
`outside_prime_of_two_prime_support` proves H2 for all positive
exponents when the reduced numerator is prime. Under closed support,
the prime-power order constraints force the order of p modulo q to
equal the entire local length at p, and vice versa.

Also under closure, the local sum at p is a positive power qᵛ
because it is 1 modulo p. That congruence forces the order of q
modulo p to divide v. Therefore v is at least the local length at q,
which is one greater than the exponent at q in N². The same
argument at the other prime leaves both p and q in the reduced
numerator, contradicting primality.

## Inputs supported on 3 and one other prime

The theorem `outside_prime_of_support_three_and_prime` covers every
input greater than one whose support is contained in {3, p} for some
supported prime p. The local sum at p has length k = 2v_p(N)+1 and
exceeds k. It is coprime to p, and its valuation at 3 is at most
v₃(k). If its factors all belonged to {3, p}, it would therefore
divide k, a contradiction. This argument allows arbitrary exponents
and does not require the reduced numerator to be prime.

For two supported primes both congruent to 3 modulo 4,
`outside_prime_of_two_primes_three_mod_four` proves that one prime
divisor of σ(N²) lies outside the support. Closed support would
force the order of either base modulo the other to divide an odd
local length. Both bases would then be quadratic residues modulo
each other, contradicting quadratic reciprocity.

## Three prime factors congruent to 3 modulo 4

For odd N with at most three supported primes, all 3 modulo 4,
`outside_prime_of_at_most_three_primes_three_mod_four` proves H2
when the reduced numerator is prime. Under closed support,
quadratic reciprocity forbids a pair of opposite divisibility edges
between local sums and their supported prime factors. Every base
has an outgoing edge and none can point to itself. For three
vertices this forces a directed triangle and exactly one prime
factor in each local sum. Its exponent must be even because the
local sum is 1 modulo its base and the reverse quadratic symbol
is −1. All local sums are squares, so every valuation of the
reduced numerator is even, contradicting primality.

## Platform reduction

The [checked reduction](../../reductions/oeis-a193072.R2.H2.R1.lean)
discharges supports of size at most two and the three-prime case
where all primes are 3 modulo 4. It leaves two explicit hypotheses,
for the mixed three-prime case and for supports of size at least four.
Both hypotheses carry the local divisor-count bound and the
requirement that the full local length occurs as an exact order at
a supported prime.

The unrestricted H2 still requires a proof for inputs outside these
exponent hypotheses.
