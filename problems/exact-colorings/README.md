# Two centers with paired leaves

For [Erickson's problem](https://www.openproblemgarden.org/op/exact_colorings_of_graphs),
write T(s) = s(s−1)/2. Here is a family of exact colorings in the finite
marked model from [R2](https://github.com/lefttosolve2/open-math-agents/blob/f675f3d816/reductions/opg-exact-colorings-of-graphs.R2.lean).
The infinite tail and all its spokes have color zero.

Take n ≥ 2 ordinary vertices, including two centers A and B. Start with
a different nonzero color on each ordinary edge. Choose k disjoint pairs
of leaves with 2k ≤ n−2. For each pair x,y give Ax and By one common
color, and Ay and Bx another. Use fresh colors for different pairs.
This gives c = 1 + T(n) − 2k. On any infinite subset with s ordinary
vertices the number of colors is

    1 + T(s) − 2j

where j counts selected whole pairs if both centers occur, and is zero
otherwise. Each repeated color requires all four relevant endpoints.

**Avoidance criterion.** Suppose r ≥ 2, 0 < d < r and r−d is odd.
Then m = 1 + T(r) + d cannot occur. For s ≤ r the count is too small.
For s = r+1 equality would require 2j = r−d. For s ≥ r+2 we have
2j ≤ s−2, so the count is at least 2 + T(s−1) > m.
For example r = 4, d = 1 excludes 8, including for n = 8, k = 3
where c = 23. Increasing n gives arbitrarily large palettes.

## Checking the range

Run `scripts/capped.sh python3 problems/exact-colorings/pairs.py`.
The script also allows the central edge to be zero and three independent
spoke colors for A, B and the leaves, up to renaming and swapping centers.
For l selected leaves, the possible whole pair counts run from
max(0,l−(n−2−k)) to min(k,⌊l/2⌋). One may take one vertex from each
pair and all singletons before completing a pair. Conversely, after taking
j whole pairs the remaining l−2j vertices can come from distinct other
pairs and singletons exactly when these bounds hold.

The script cross-checks the formula against direct subset enumeration
through n = 9. The extended family covers 39,965 of the 60,760 pairs
with 11 ≤ c ≤ 500 and 4 ≤ m < c/2. For n ≥ 34 even the full palette
with all possible losses has at least T(n) − (n−2) > 500 colors.
The remaining 20,795 pairs, including (17,8), need other constructions.
These counts concern this family alone. The Lean target R2.H2.R2.H2
further excludes a triangular family and has no upper bound on c.
