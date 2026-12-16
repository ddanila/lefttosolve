# A230811 and simultaneous local strong tests

[Gupta's conjecture](https://oeis.org/A230811) excludes six consecutive
odd numbers that are each prime or strong pseudoprime to base two.
[LocalSieve.lean](LocalSieve.lean) proves an obstruction to arguments
that test only small factors and impose a lower bound on the number of
factors. It leaves the conjecture open.

## What Lean proves

Given any cutoff B, quota k and lower bound L, `local_tests` produces
x > L with x ≡ 2641 modulo 12600. At each of the six positions n = x + 2i,
every prime divisor up to B and at least k distinct additional prime
divisors above max(B,10) occur to exponent one and pass a common test
within that position.

Write n − 1 = 2ˢd with d odd. The formal test is bᵈ = 1 modulo each
selected prime. The translation to the usual strong test uses oddness
of d and the residues of x modulo 8.

| Offset | n mod 8 | b | Strong test on selected factors |
|---|---|---|---|
| 0 | 1 | −2 | 2ᵈ ≡ −1 |
| 2 | 3 | −2 | 2ᵈ ≡ −1 |
| 4 | 5 | −4 | 2²ᵈ ≡ −1 |
| 6 | 7 | 2 | 2ᵈ ≡ 1 |
| 8 | 1 | −2 | 2ᵈ ≡ −1 |
| 10 | 3 | −2 | 2ᵈ ≡ −1 |

At offset four the exponent 2d is allowed because s = 2. At every
other offset s ≥ 1. Taking k ≥ 2 makes every term composite.
The theorem gives no test on unselected large prime powers. A proof
using the full cofactor, or imposing other restrictions on large
factors, could still work.

## Construction

Begin with the [small-prime congruences](../../CANDIDATES-notes.md#a230811-and-fixed-prime-divisors).
The key is to refine any existing progression without changing
previously fixed tests. Choose a prime r larger than its modulus,
the cutoff, the offset, and all factors previously chosen at this position.
Take a prime divisor p of the absolute value of
1 + b + ⋯ + bʳ⁻¹. This sum has magnitude greater than one. If b ≡ 1
modulo p, then p divides r and also b − 1, impossible since r > 5.
Thus b has order r modulo p, so p > r.

Impose n ≡ 1 modulo r and n ≡ p modulo p² by the Chinese remainder
theorem. The second congruence fixes the exact valuation. The first
forces r to divide d since r is odd, so bᵈ ≡ 1 modulo p. Iterating
this refinement preserves all earlier constraints and leaves an entire
progression of starts.

## Replay

With Lean 4.33.1 and the upstream Mathlib on LEAN_PATH, run
`scripts/capped.sh lean -j3 -DautoImplicit=false problems/a230811/LocalSieve.lean`.
The axiom report for `local_tests` contains only `propext`,
`Classical.choice` and `Quot.sound`.
