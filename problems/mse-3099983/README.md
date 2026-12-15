# MSE 3099983 · Extending the near misses

The [original question](https://math.stackexchange.com/q/3099983) gives
two 5×5 tables with one nonsquare each. Combining their columns gives
five row labels and six column labels. We checked whether a solution
could keep **any two rows and any two columns** from this combined table,
even if the remaining entries are arbitrarily large.

Run `scripts/capped.sh python3 problems/mse-3099983/anchors.py`.
The [checker](anchors.py) reconstructs the labels from the first row and
column and verifies both missing squares. Of the 150 choices of two rows
and two columns, 111 have all four sums square. Among these, 102 extend
to 4×5 and 78 extend to 5×4. None extend to 5×5.

For fixed labels $x<y$ on one side, a compatible label $z$ on the other
side gives $x+z=u^2$ and $y+z=v^2$ with $0\le u<v$. Thus
$(v-u)(v+u)=y-x$. Every factor pair of equal parity determines one
candidate $z$. We allow signed labels, so translating all rows by an
integer and all columns by its negative preserves the exclusion.

Apply this enumeration in both directions. Each additional row has a
set of compatible columns containing the two fixed columns. Three new
rows complete the grid exactly when their sets share at least five
columns. The program checks all such triples, pruning any pair already
below five. It repeats with rows and columns interchanged.

The integer search leaves the root open. A grid sharing
fewer labels, or a rational extension requiring rescaling, remains possible.
