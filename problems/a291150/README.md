# A291150

[Sun’s conjecture](https://oeis.org/A291150) asks for positivity everywhere and restricts where the count can be one. The [singleton proof](../../proofs/oeis-a291150.R2.H1.lean) proves the converse for all 18 listed indices. It enumerates sorted triples, recovers the last coordinate from the remaining square and rejects composite candidates by a proper divisor.

For each row, both triples have squared norm 2m+1. The [reduction](../../reductions/oeis-a291150.R2.lean) therefore gives at least two representations of every index m+2w². The first row is due to @vavo in desk note #1948826.

| m | First triple | Second triple | Primes |
|---|---|---|---|
| 4 | (1,2,2) | (0,0,3) | 11, 11 |
| 20 | (3,4,4) | (1,2,6) | 41, 71 |
| 29 | (3,5,5) | (1,3,7) | 73, 139 |
| 37 | (5,5,5) | (1,5,7) | 97, 163 |
| 65 | (5,5,9) | (1,7,9) | 577, 643 |

H2 remains open. Outside the list and these families it asks for two distinct w values whose residual norms each have a prime triple. This is stronger than the original multiplicity requirement. A local probable-prime screen through 5,000 found no exception to H2.
