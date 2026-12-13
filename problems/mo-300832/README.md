# MO 300832 · A sieve for the two powers

[Sun's question](https://mathoverflow.net/q/300832) asks whether every integer
above 1 is a sum of two squares, a power of 3 and a power of 5. Earlier
reductions cover the range through 10150. The [Lean reduction](../../reductions/mo-300832.R1.H2.R1.H2.R1.lean)
treats the remaining range. Both new hypotheses are open.

## Exact test for an exponent pair

For a candidate pair c, d with 3ᶜ + 5ᵈ ≤ n, subtract the powers. A zero
remainder succeeds. Otherwise strip powers of two to get the odd part m.
By `screen_iff`, the pair works exactly when

1. m is 1 modulo 4, and
2. every prime divisor p of m congruent to 3 modulo 4 with p² ≤ m has
   even valuation.

Indeed if a larger such prime divides m, its cofactor is smaller than p
and passes the full two-square criterion by the second condition. But this
cofactor must be 3 modulo 4 by the first condition, impossible for a sum
of two squares. For odd n the remainder is already odd. For even n the
second hypothesis handles zero separately and allows every positive
power of two in the decomposition.

## Why a fixed search window fails

The unconditional theorem `gaps` proves that for any B, L and T there is
an n > T such that every integer from n to n + L escapes every choice
of c, d ≤ B, regardless of the two squares. This applies to every finite
list of exponent pairs.

For each position i and shift s = 3ᶜ + 5ᵈ, take a fresh prime p congruent
to 3 modulo 4 and impose n + i ≡ s + p modulo p². The Chinese remainder
theorem permits all these conditions at once with arbitrarily large n.
Any two squares covering that request would sum to a number with p-adic
valuation one. Thus a proof needs to allow growing exponents. This
obstruction leaves the original conjecture open.
