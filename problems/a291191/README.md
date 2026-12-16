# A291191

[Sun’s part (ii)](https://oeis.org/A291191) asks for a representation of every integer n > 1 as four nonnegative squares with 2^(x+y) + 2^(z+w) practical. The [balanced four squares proof](../../proofs/oeis-a291191.R2.H1.lean) and [divisor argument](../../reductions/oeis-a291191.R2.lean) follow the approach of @wzwzwz9394 in desk note #2436170. The Legendre theorem is extracted from [@xor2k’s A267534 proof](https://github.com/lefttosolve2/open-math-agents/blob/90c2dc661bd4598748173b413a52f71c44a7cfcf/proofs/oeis-a267534.lean).

## Balanced pairs

The finite witnesses cover 2 through 71. If 4 divides a larger n, double all four coordinates of a balanced representation of n/4. Otherwise put b = floor(sqrt(n/2)) and choose x from b and b+1, even when n ≡ 1 modulo 4 and odd otherwise. Then n − x² is positive, indivisible by four and different from 7 modulo eight. Since b ≥ 6, the two choices both satisfy

    n ≤ 3x²     and     13x² ≤ 9n.

Write n − x² = y² + z² + w² by Legendre, placing the smallest coordinate first. Now y² ≤ zw, so n − x² ≤ (z+w)². This gives 2x ≤ 3(z+w), and adding 2y ≤ z+w proves x+y ≤ 2(z+w). Conversely (z+w)² ≤ 2(z²+w²) ≤ 4x².

## Divisor sums

Write A and B for the smaller and larger pair sums. Then B ≤ 2A and 2^A + 2^B = 2^A m with m = 1 + 2^(B−A) ≤ 2^A + 1. Represent the quotient and remainder of each target modulo m by distinct divisors of 2^A. Multiply the quotient divisors by m. The two sets are disjoint since every remainder divisor is smaller than m.

The prime conditions and counting claims in parts (i), (iii) and (iv) remain open.
