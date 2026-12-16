# A300139

[Sun's two conjectures](https://oeis.org/A300139) concern different
restrictions on a sum of four squares. For the first, the
[reduction](../../reductions/oeis-a300139.R2.lean) gives an exact
bijection between representations of n and of 16n.

At 16n all four coordinates are even by reduction modulo eight.
Since 4x−3y is an even square it is divisible by four, forcing y to
be divisible by four. After halving, the number of odd coordinates is
zero or four, and the second coordinate is even. All coordinates can
therefore be divided by four. The order and square tests are preserved
in both directions.

The [base certificate](../../proofs/oeis-a300139.R2.H1.lean) gives the
full implication from membership in the listed families to count one.
Each base is at most 9080, so no coordinate reaches 96. Lean checks
that a list of 104 pairs contains every admissible (x,y) in this box.
For each base and pair it searches z through the square root of the
remainder and recovers w by integer square root. It checks every match
against an explicit witness and verifies that the witness itself works.
The theorem `A300139Bases.family` then propagates uniqueness to zero
and every power-of-sixteen multiple of the twenty positive bases.

Two tasks remain. For inputs indivisible by sixteen outside the list,
H2 asks for at least two representations. H3 concerns the second
conjecture and asks for a representation with 3x−y twice a square
and either 5x or y square, again only for inputs indivisible by sixteen.
Here scaling up suffices because the conclusion only asks for existence.
