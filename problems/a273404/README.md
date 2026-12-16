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
