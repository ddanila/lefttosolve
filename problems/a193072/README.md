# A193072 outside-prime condition

The Lean theorem `squarefree_outside_prime` proves the outside-prime
condition in `oeis-a193072.R2.H2` for every squarefree input (N>1).
If the reduced numerator of σ(N²)/N² is prime, some prime divides σ(N²)
and does not divide N². The theorem `outside_prime_of_three_exponent_le_four`
also covers inputs whose positive prime exponents are all congruent to
1 modulo 3 and whose exponent at 3 is at most 4.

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

When the exponent at 3 is 4, the local divisor sum for 3⁸ also forces
757 into the support. Closure gives the additional chain
757 → 14713 → 19 → 127 → 5419 → 313. All six primes contribute
a factor of 3, making ten contributions in total. At most eight
can cancel against N², leaving the same contradiction.

The unrestricted H2 still requires a proof for inputs outside these
exponent hypotheses.
