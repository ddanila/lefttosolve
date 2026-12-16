# A273404

[Sun's conjecture](https://oeis.org/A273404) concerns ordered nonnegative
quadruples with z ≤ w, x + 24y square and x² + y² + z² + w² = n.
Unlike [A282226](../a282226/README.md), x need not itself be square.

The [reduction](../../reductions/oeis-a273404.R2.lean) proves a(16m) = a(m).
Modulo eight a sum of four squares divisible by eight has no odd terms.
Since y is even and x + 24y is an even square, x is divisible by four.
After halving, the number of odd coordinates must be zero or four, and
the first is even. Hence all four original coordinates are divisible by
four. Dividing by four preserves the square condition and the order.
This gives a bijection for all m, including zero.

The [finite proof](../../proofs/oeis-a273404.R2.H1.lean) checks 593 inputs
through 632 indivisible by sixteen. Each row packs two quadruples as
x + 32y + 1024z + 32768w. Lean checks the decoded tuples directly.
The nine listed exceptions need one witness each, all other inputs need
two distinct witnesses. This proves the claimed implication without
asserting uniqueness at the exceptions.

The remaining task is to find two representations for every n > 632
indivisible by sixteen. Unboundedness along a subsequence does not
imply this uniform lower bound.

## Two distinct first pairs

[Prefixes.lean](Prefixes.lean) gives an arithmetic test for a fixed pair
(x,y). Besides the square condition and x²+y² ≤ n, every prime congruent
to 3 modulo 4 must occur with even valuation in n−x²−y². The sum of two
squares theorem supplies the last two coordinates in either order.
Two different passing pairs suffice for the required lower bound.

For every t > 0 and z,w ≥ 0 this proves a(145t⁴ + z² + w²) ≥ 2.
Use (t²,12t²) and (12t²,t²). The square conditions are (17t)² and (6t)².

[The independent search](check_prefixes.py) checks all 936,907 eligible
inputs from 633 through 1,000,000 using 137 pairs ordered by x²+y²,
ending at (84,10). Run `scripts/capped.sh python3 problems/a273404/check_prefixes.py`.
This finite calculation has no Lean certificate.

No fixed list works globally. For each shift j below a chosen bound,
impose n ≡ j+p modulo p² with a different prime p ≡ 3 modulo 4.
The Chinese remainder theorem keeps n ≡ 1 modulo 16 as well.
Then n−j cannot be a sum of two squares since its p-adic valuation
would be one. The resulting progression contains arbitrarily large
inputs, forcing x²+y² to exceed any fixed cutoff.

Lean 4.33.1 checked the file against the original statement and R2.
With both modules on LEAN_PATH, run
`scripts/capped.sh lean -j1 -DautoImplicit=false problems/a273404/Prefixes.lean`.
The axiom reports for family and escape list propext, Classical.choice
and Quot.sound. Neither depends on the conjecture in the statement.
