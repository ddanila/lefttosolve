# MO 226124

[The question](https://mathoverflow.net/questions/226124) asks whether the full
3 × 3 × ω board is winning. Study the positions with two infinite columns
and finitely many additional cells. Prior desk notes by @Qwer2077 and
@treybeathard-jpg describe the one-column counting argument.

## Finite decision theorem

[Strip.lean](Strip.lean) imports the actual statement module at Git blob
`ba35c53b8e7291f5671b4197eeb0fe23beaa0c62`. Lean checked `pair_test`
and `matching` with only `propext`, `Classical.choice` and `Quot.sound`.
This is a partial result. The full board has nine infinite columns.

Call the column at (0,0) the axis and the one at (0,1) the second
column. Suppose both are infinite and a finite set F contains all
remaining cells. No shape assumption on F is needed. A losing board
with N legal axial moves must have at least N other cells. Each such
move has a winning reply off the axis. Reusing the same reply at
two different heights would leave two losing boards connected by
one axial move. Thus cutting the second column to any finite height
always leaves a win for the next player.

Write B = |F| + 1 and H for an upper bound on the heights of cells in F.
Let W(n,t) be the outcome after cutting the axis to height n and the
second column to height n−t. A cut at height h keeps levels below h.
The counting argument gives a win whenever t > B and t ≤ n.
For each subset of the fringe keep the following data at n.

* The outcomes W(n,t) for 0 ≤ t ≤ B.
* Whether a positive axial cutoff at most n has already left a loss.

The last B rows of these data determine the next row once n ≥ H+B.
An axial move uses the prefix flag or one of the preceding rows.
A second-column move uses a larger gap in the current row. A fringe
move uses the same gap on a smaller fringe. The proof of `advance`
therefore uses well-founded induction on bites and descending induction
on the gap.

A repeated window forces all subsequent windows to repeat. Since two
distinct losing axial cutoffs are impossible, no new one can occur
after a repeat. The theorem `above_limit` gives a uniform stopping point
H+B plus the cardinality of the finite window type. The smaller
`stop_at_repeat` criterion avoids evaluating that cardinality.
Finally `test_correct` unfolds all remaining fringe moves with a depth
bound of |F|+1. The only game outcomes it needs are on finite boards.

## Two opening bites

Write (a,b) for the residual board after biting (1,0,a) and (0,2,b)
in either order. These bites leave precisely the two infinite columns
above. The theorem `matching` proves that no two losing pairs share a
coordinate. Each losing pair rules out both of its bites as winning
openings, since the opponent can play the other bite.

[strip.py](strip.py) explores this family. It uses only reachable
fringes, which are closed under taking another fringe bite. For finite
off-axis columns it computes the unique losing axial height by taking
the first positive integer missing from the cutoffs of the children,
counting a child's cutoff only when it exceeds the height of the bite.
It compares this calculation against direct minimax for downward-closed
off-axis heights up to two and axial heights one through five.

Run from the repository root with

```sh
scripts/capped.sh python3 problems/mo-226124/strip.py 3 9
```

The numerical search finds exactly (0,0), (1,3) and (2,6) losing
in 0 ≤ a ≤ 3 and 0 ≤ b ≤ 9. At (3,9) the windows at 217 and 505
agree. The next player can win by biting (1,2,1). This defeats the
simple extrapolation b = 3a. These numerical results have not been
certified in Lean.

Extending the same search to b ≤ 12 adds (3,11). The command
`scripts/capped.sh python3 problems/mo-226124/strip.py 3 12` reports
equal windows at 309 and 597. The four pairs each give an answer to
the opening (1,0,a) for 0 ≤ a ≤ 3. Other opening heights and other
columns are unresolved by this calculation.
