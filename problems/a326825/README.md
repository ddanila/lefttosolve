# A326825 — a restriction on the parity walk

For the [triangular-number iteration](https://oeis.org/A326825), let H increase by one after each odd input and decrease by one after each even input. [Barrier.lean](Barrier.lean) proves that for every starting value, every time N and every integer b there is a time i ≥ N with H(i) outside [b,b+4]. In particular no eventually repeating balanced parity pattern with partial sums spanning at most four can occur.

The theorem concerns the unrestricted iteration, even after it visits 1 or 5. It leaves open whether every positive orbit visits one of those values.

## The barrier

Write T(a) = a(a+1)/2. Choose a and b with a ≡ 3 modulo 4, b odd, b ≥ a+4 and T(b) = 2T(a)+1. Starting with (323,457), the following update preserves the conditions and makes a arbitrarily large.

    a' = 577a + 408b + 492
    b' = 816a + 577b + 696

This comes from multiplying (2b+1) + (2a+1)√2 by 577+408√2, of norm one. Choose B = T(a) at least as large as the starting value on the tail. Translate the proposed band to levels 0 through 4.

For an input n at level h, the quantity n/2^h is unchanged on an even step and strictly increases on an odd step. The proof bounds it using the following invariant.

| Level | Restriction on n |
|---|---|
| 0 | n ≤ B |
| 1 | n ≤ 2B |
| 2 | n ≤ 4B |
| 3 | n ≤ 8B+a, with any excess over 8B odd |
| 4 | n ≤ 16B or n is odd |

At level 4 an odd input immediately leaves the band. Even steps preserve the restrictions by halving. On odd steps from levels 0 and 1, use the even bound B and the next available triangular upper bound 2B+1 respectively. At level 2 the triangular numbers flanking 4B are 4B−a and 4B+a+1. Only the latter can produce an excess over 8B, and it is even, so the resulting input is odd. At level 3 the analogous pair is 8B+4−b and 8B+5+b. The margin b ≥ a+4 ensures the smaller one cannot produce an excess over 16B. Again the larger one is even.

Thus any walk staying in the band would have a bounded, strictly increasing integer score 5·2^(4−h)·n + (4−h). This proves the contradiction.

## Verification

Run `scripts/capped.sh lean -j2 -DautoImplicit=false problems/a326825/Barrier.lean` in the project Mathlib environment with Lean 4.33.1. Both `TriBarrier.no_strip` and `TriBarrier.leaves_band` report only `propext`, `Classical.choice` and `Quot.sound`. The file copies the catalog recurrence into a standalone namespace for research.
