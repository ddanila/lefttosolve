# A301303

[Sun’s conjecture](https://oeis.org/A301303) requires a representation at every positive integer and restricts where exactly one can occur. The weighted norm x² + 23y² must be 2ᵏm³ with k in {0, 1, 2} and m positive.

## Scaling and exact counts

The [reduction](../../reductions/oeis-a301303.R1.lean) doubles all four coordinates. Multiplication of the weighted norm by four sends k to k+2 modulo three, absorbing a factor of eight into the cube when necessary. In reverse, when k is zero or one and the norm is divisible by four, m must be even. Thus the power condition survives division as well. If n is even, every tuple at 4n has even coordinates by the square residues modulo eight. This proves a(4n) = a(n) on even inputs.

The [finite proof](../../proofs/oeis-a301303.R1.H1.lean) certifies counts of one at 1, 2, 4 and the eight isolated exceptions. For n ≤ 1367, x and y are at most 36 and m is below 32. The checker recovers x from the weighted norm and w from the ordinary norm. It also checks two distinct tuples at four times each isolated exception. Together with scaling this proves the converse of the proposed restriction, including all powers of two.

## Remaining inputs

Multiplication of all coordinates by d³ multiplies the input by d⁶ and replaces m by d²m. This injection preserves distinctness. A least unlisted input with fewer than two representations must therefore be indivisible by four, and removing any nontrivial sixth power must leave one of 1, 2, 3, 7, 115, 151, 219, 267, 1151 or 1367. Proving two representations throughout this remaining set is open.
