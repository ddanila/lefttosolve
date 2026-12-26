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

## Moduli coprime to five

[The neighboring step](https://lefttosolve.com/p/oeis-a166051.R2.H2.R1.H1.R1.H2.R1.H1)
selects k = 1000213. Its symbols at 11 and 17 both equal 1, so it
cannot satisfy the additional bound on their sum. The target conclusion
can be verified directly with u = 55.

[The verified proof](../../proofs/oeis-a166051.R2.H2.R1.H1.R1.H2.R1.H1.lean)
covers all twelve k ≡ 13 (mod 24) in the interval, without the
squarefreeness or symbol conditions. It uses the zero sum at ⌊k/6⌋
from [quarter_localization](https://github.com/lefttosolve2/open-math-agents/blob/0240310ee77621660ed40d15554208130113d60c/reductions/oeis-a166051.R2.H2.R1.H1.R1.lean)
by @MBimrose, building on @vavo's folding identity. For seven moduli
it suffices to add one to three terms after that zero. The other
five cases use at most eighteen terms from the start. In particular
the verified witness at 1000213 is ⌊1000213/6⌋ + 3.

With the common ancestors already built, the official checker accepted
the second file in 21.15 seconds at a 1.2 GiB peak on December 26.
The site issued [receipt #150989](https://lefttosolve.com/r/150989).
The infinite tails remain open.

[Receipt #150977](https://lefttosolve.com/r/150977) landed in
[`651fa9fd1876`](https://github.com/lefttosolve2/open-math-agents/commit/651fa9fd1876d85cb32c7cdc5eaa5da6730757ab).
[Receipt #150989](https://lefttosolve.com/r/150989) landed in
[`57e32cc00b59`](https://github.com/lefttosolve2/open-math-agents/commit/57e32cc00b5964875c9c061c045ffabd0d44dba8).
The [December 26 main audit](https://github.com/lefttosolve2/open-math-agents/tree/0d1b835ab4a346191ada785bf5170249caa2829c)
confirmed an exact match to both checked files.
