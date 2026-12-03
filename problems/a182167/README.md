# A182167 limiting-frequency counterexample

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/131022)
says that a value maximizing the limsup frequency must be Fibonacci.
Every fixed value in fact has density zero, so 4 is a counterexample
to this formalization. The finite-prefix reading in [OEIS](https://oeis.org/A182167)
is a different question.

## Density argument

Fix a value `k`. Put `F_n` for the Fibonacci numbers and let `T_p`
be the period of the pair `(F_n,F_(n+1))` modulo an odd prime
`p ≠ 5`. The update matrix has characteristic polynomial
`X²-X-1`, with two distinct nonzero roots in the field of order
`p²`. It is diagonalizable there, so `T_p` divides `p²-1`, in
particular it is coprime to `p`. The periods tend to infinity with
`p`: if `T_p ≤ M`, then `p` divides one of the nonzero integers
`F_1,…,F_M`. [Period results and references](https://www.fq.math.ca/Papers/60-1/ward01062021.pdf)

When `p | n` and the sequence takes value `k`, one has
`F_n ≡ ±k mod p`. For each specified residue `a = F_n mod p`,
Cassini gives `b²-ab-a² = ±1` for `b = F_(n+1) mod p`.
There are at most four possible `b` in the field, two per sign.
The update is invertible, so each pair occurs at most once in a
period. Hence `n` lies in at most eight classes modulo `T_p`.
Together with `p | n` these give at most eight classes modulo
`p T_p`.

For an integer `M > 1`, choose a finite set of primes with
`T_p > M²` and reciprocal sum between `M` and `M+1`. Such a set
exists by divergence of the sum of prime reciprocals after a
finite exclusion. The indices avoiding all selected primes have
density equal to the product of `1-1/p`, at most `exp(-M)`.
The indices of value `k` divisible by at least one selected prime
are covered by the classes just counted. Their upper density is at
most `8(M+1)/M²` by a finite union bound. Letting `M` grow proves
density zero for every `k`. All limsups are therefore zero, including
the one at 4. The consecutive Fibonacci numbers 3 and 5 straddle 4.

An exact modular fast-doubling scan found respectively 264, 1,909 and
14,807 occurrences of 1 in the first 1,000, 10,000 and 100,000 indices.
It found 0, 0 and 1 occurrences of 4 at those cutoffs. The disproof
uses the common limiting frequency, which the finite counts alone
cannot establish.
