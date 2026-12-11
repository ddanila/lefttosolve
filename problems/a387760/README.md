# A387760 periodic sieve

[PeriodicSieve.lean](PeriodicSieve.lean) checks that if both
64·3^k − 1 and 64·3^k + 1 are prime for k > 256, then k is in
one of 756 residue classes modulo 5040. It rules out the other
85 percent of classes uniformly in the exponent.

The proof checks that 3^5040 is 1 modulo each of 36 listed moduli.
For every excluded residue, a listed modulus is a proper divisor
of at least one of the two proposed primes. Lean computes the
surviving count with kernel reduction. The surviving classes
still require a separate argument to close the unbounded leaf.
