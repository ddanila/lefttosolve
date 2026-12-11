# A193072 outside-prime condition

The Lean theorem `squarefree_outside_prime` proves the outside-prime
condition in `oeis-a193072.R2.H2` for every squarefree input (N>1).
If the reduced numerator of σ(N²)/N² is prime, some prime divides σ(N²)
and does not divide N². The theorem `outside_prime_of_exponent_classes`
also covers inputs whose positive prime exponents are all congruent to
1 modulo 3 and whose exponent at 3 is at most 1.

For each prime p in the support of N, the exponent condition makes
p²+p+1 divide the corresponding local factor of σ(N²). If every prime
divisor of σ(N²) were in the support, the support would therefore be
closed under taking prime divisors of p²+p+1. Such a divisor is either
3 or is 1 modulo 3 by the multiplicative order of p modulo that prime.
In the latter case its own local factor is divisible by 3. Thus 3
belongs to the support, and closure forces the chain
3 → 13 → 61 → 97 → 3169. Each of the four primes after 3 contributes
a factor of 3 to σ(N²). At most two factors of 3 can cancel against N²,
so the reduced numerator would be divisible by 9, contradicting primality.

The unrestricted H2 still requires a proof for inputs outside these
exponent hypotheses.
