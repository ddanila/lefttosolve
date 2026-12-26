# A166051

[OEIS A166051](https://oeis.org/A166051) asks if 165 is the last
nonsquare modulus of the specified form with nonnegative partial Jacobi
sums through half the modulus. The [first step](https://lefttosolve.com/p/oeis-a166051.R2.H2.R1.H1.R1.H1.R1.H1)
requires a negative sum by k/4. The residue classes modulo 840 and
1000000 < k ≤ 1000300 isolate k = 1000045.

Write χ(i) for the Jacobi symbol (i/k). When χ(2) = −1, χ(3) = 1
and χ(5) = 0, the terms at 7 and 14 cancel. The proof reduces the
sum through 18 to 2 + χ(11) + χ(13) + χ(17).

[The Lean identity](../../proofs/oeis-a166051.R2.H2.R1.H1.R1.H1.R1.H1.lean)
only needs χ(2) = −1. It gives

    S(18) = 1 + χ(3) + χ(3)χ(5) + χ(11) + χ(13) + χ(17).

At k = 1000045 the last three symbols all equal −1 and S(18) = −1.
The argument uses neither squarefreeness nor the remaining sign
hypotheses. The official checker accepted on December 26 in 312.41
seconds at a 3.8 GiB peak, including 305.21 seconds building the
dependencies. The site issued [receipt #150977](https://lefttosolve.com/r/150977).
