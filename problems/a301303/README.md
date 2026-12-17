# A301303

[Sun’s conjecture](https://oeis.org/A301303) requires a representation at every positive integer and restricts where exactly one can occur. The weighted norm x² + 23y² must be 2ᵏm³ with k in {0, 1, 2} and m positive.

## Scaling and exact counts

The [reduction](../../reductions/oeis-a301303.R1.lean) doubles all four coordinates. Multiplication of the weighted norm by four sends k to k+2 modulo three, absorbing a factor of eight into the cube when necessary. In reverse, when k is zero or one and the norm is divisible by four, m must be even. Thus the power condition survives division as well. If n is even, every tuple at 4n has even coordinates by the square residues modulo eight. This proves a(4n) = a(n) on even inputs.

The [finite proof](../../proofs/oeis-a301303.R1.H1.lean) certifies counts of one at 1, 2, 4 and the eight isolated exceptions. For n ≤ 1367, x and y are at most 36 and m is below 32. The checker recovers x from the weighted norm and w from the ordinary norm. It also checks two distinct tuples at four times each isolated exception. Together with scaling this proves the converse of the proposed restriction, including all powers of two.

## Remaining inputs

Multiplication of all coordinates by d³ multiplies the input by d⁶ and replaces m by d²m. This injection preserves distinctness. A least unlisted input with fewer than two representations must therefore be indivisible by four, and removing any nontrivial sixth power must leave one of 1, 2, 3, 7, 115, 151, 219, 267, 1151 or 1367. Proving two representations throughout this remaining set is open.

## Split primes

[Rotate.lean](Rotate.lean) proves that a(p⁶n) ≥ 2 whenever p is prime,
p ≡ 1 mod 4 and n has a tuple with w > 0. This covers all nine listed
bases other than 1. Write p = u² + v² and take A = |u² − v²|, B = 2uv.
Both are positive, have opposite parity and satisfy A² + B² = p².
The two candidates Az + Bw and Bz + Aw exceed pz. They cannot both equal
pw, since equality between them forces z = w. Choose one different from
pw and pair it with the absolute value of the complementary coordinate.
Sorting and multiplying by p² gives the required norm and differs from
ordinary cubic scaling even after sorting.

Checked with Lean using the staged R1 module (Git blob
`aa9709a7f2420b496d9ffceafa83639ebbbe1a70`). The theorem
`A301303.seeds` uses only propext, Classical.choice and Quot.sound.
The tuple for 1 has z = w = 0, so a different first pair is needed
there. This argument also leaves primes congruent to 3 modulo 4 and
the sixth-power-free case open.
