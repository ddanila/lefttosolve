# A331784 asymptotic bridge

The H1 step of the merged reduction with blob `9fcb506fe877e942bfc18ea269318a2043878a7e` assumes the integer-scaled inequalities of H2 and asks for asymptotic equivalence for any predicate satisfying the distinct-prime-index recursion. The parent proves `unique_distinct`, which identifies that predicate with `P2`. [Merged reduction](https://github.com/lefttosolve2/open-math-agents/blob/03274779dc11f8c83255046bb0e4b95d99ebd3ad/reductions/oeis-a331784.R1.H2.R1.lean)

Apply Mathlib's `isEquivalent_iff_tendsto_one` after establishing that `x / log (log x)` is eventually nonzero. The eventual positivity of both `x` and `log (log x)` permits division of the assumed bounds. With `k ≥ 2` and `1 / k < ε`, they trap the normalized count between `1 - 1 / k` and `1 + 1 / k`. The bridge does not require proving that the scaled inequalities hold.

The exact recursion for `P2` matched all 63 published A331912 values. It admitted 420, 3,869, 36,393 and 348,305 integers through the successive powers of ten from 1,000 to 1,000,000. The corresponding normalized counts were approximately 0.81171, 0.85904, 0.88925 and 0.91458. These finite observations leave H2 open. [OEIS b-file](https://oeis.org/A331912/b331912.txt)

The all-state GitHub search, public queue, upstream proof tree, settled files, and pinned external libraries showed no exact H1 proof on 3 December. The literature search found the source sequences and the original question. Mathlib supplies the quotient-limit lemma, and the parent supplies uniqueness. Those are sufficient for the conditional H1 argument.
