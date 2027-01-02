import SquareRatio.Consequence
import SquareRatio.Global

/-!
Square-index prime ratios, the common sequence of OEIS A161846 and A161847.

* `SquareRatio.cipolla` gives the second term for the nth prime.
* `SquareRatio.moving` gives the uniform expansion of moving averages.
* `SquareRatio.asymptotic` spells out the limit and eventual strict inequality.
* `SquareRatio.cesaro` gives the expansion for the average starting at 1.
* `SquareRatio.lower` bounds all sufficiently late individual ratios from below.
* `SquareRatio.many` gives a lower bound for the count of strict undershoots.
* `SquareRatio.dips_often` proves that there are infinitely many such terms.

No pointwise convergence of the ratios is assumed or asserted.
-/

#print axioms SquareRatio.cipolla
#print axioms SquareRatio.moving
#print axioms SquareRatio.asymptotic
#print axioms SquareRatio.cesaro
#print axioms SquareRatio.lower
#print axioms SquareRatio.many
#print axioms SquareRatio.dips_often
