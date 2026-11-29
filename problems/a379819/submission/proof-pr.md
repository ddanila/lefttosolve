Proves the three conjectures and uniqueness of the calibration system in [OEIS A379819](https://oeis.org/A379819).

Use the linear functional that sends the monomial of degree j to the A379818 value at 2^j times the row index. In a normalized falling-factorial basis, the even and odd binary transitions have two terms. These yield the row recursion and the Stirling diagonal. The monic residual polynomials evaluate on the calibration points to a triangular matrix with nonzero diagonal, proving uniqueness and giving the normalization.

The A379818 binomial identity adapts @agchua's existing proof. The official checker accepted this proof in 6.23 seconds at 2,138,884 KiB peak RSS, with only propext, Classical.choice, and Quot.sound.
