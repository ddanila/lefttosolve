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

## Rational extensions

Run both checks from the repository root.

```sh
scripts/capped.sh python3 problems/mse-3099983/rational.py
scripts/capped.sh python3 problems/mse-3099983/fifth.py
```

[The scaled search](rational.py) multiplies the labels by $L^2$ for
$L=2520$, the least common multiple of 1 through 10. This covers all
extensions in which each square root has reduced denominator dividing L.
After translating one fixed row to zero, every label of the scaled grid
is integral. Thus the same factor-pair argument applies without a bound
on the new labels. Modular square tests discard impossible sums before
exact integer square roots. The program also checks the unscaled counts
against the original search and recovers a 4×4 grid as a positive control.

The 111 valid anchors from the near misses still give the same counts
and no 5×5 extension. For the separate 4×4 example, none of its 36
anchors allowed a 4×5 or 5×4 extension at scale 1. At scale 2520 one
anchor allows 4×5 and none allow 5×4. Dividing the resulting roots by
their gcd of 30 gives this table. Its first two rows and columns retain
the original corner with roots 18, 234, 1122 and 1146 scaled by 84.

```text
  1512   19656   78468  110292  286104
 94248   96264  122628  145068  301224
 54747   58149   95667  123123  291291
244552  245336  256828  268268  376376
```

[The fifth-row test](fifth.py) fixes the columns at the squares of the
first row. Write the first two roots of a putative row as u/d and v/d
with the first fraction reduced. The second has the same denominator
because the squares differ by an integer. The column difference is
$4G=19656^2-1512^2$, so u and v have the same parity and

$$((v-u)/2)((v+u)/2)=Gd^2.$$

No prime dividing d divides both factors, since their difference is u.
Hence for some coprime a and b with $ab=d$, the two factors in some
order are $fa^2$ and $gb^2$ with $fg=G$. Enumerating every such pair
recovers u by absolute difference. Each remaining square multiplied by
$d^2$ must be an integer square. For $d≤10000$ exactly the four displayed
rows pass. Larger denominators and other column sets remain open.

## Reciprocal Pythagorean search

Another family has a zero corner. Four positive labels on each side must
then be squares, and each cross sum must be square. Start with two
reciprocal pairs of formal labels, $z,1/z$ on the rows and $y,1/y$ on
the columns, with $y,z>1$. Divide every label by z at the end. Write
P for the rational numbers $p>1$ such that $1+p^2$ is a rational square.

For distinct $p,q$ in P with $p<q$, join $pq$ to $q/p$. On any edge
both the product and ratio of the endpoints are squares that stay square
after adding one. This remains true if either endpoint is inverted.
In a connected component all labels therefore have the same square class.
After dividing by z the labels are rational squares and each cross sum
on an edge is a rational square too.

Take a middle edge y–z. Each other neighbour x of y gives two possible
extra rows x and 1/x, and similarly a neighbour w of z supplies columns.
Check $1+xw$ and $1+x/w$ for squareness without any size restriction.
These two tests determine all four cross sums. Keep the successful
orientations individually, so the two new rows can come from different
neighbours and so can the columns. Also try 1 as a single extra label
wherever possible. Two extra rows sharing two extra columns would finish
the grid after appending zero to both sides and clearing denominators.

[The generator](slopes.cpp) uses the larger leg divided by the smaller
leg of a primitive Pythagorean triple with Euclidean parameters
$1≤n<m≤20000$ and no prime above 61 dividing $mn(m-n)(m+n)$.
Each endpoint of a useful middle edge has degree at least two even
before adding 1, since 1 alone cannot supply two distinct extra labels.
The filter takes the smaller of the hashes of a value and its inverse.
Collisions can retain extra edges but cannot remove a required edge.
[The exact pass](cycles.py) reconstructs the rational endpoints and
rechecks their square conditions.

```sh
g++ -std=c++17 -O3 problems/mse-3099983/slopes.cpp -o .oma/slopes
scripts/capped.sh .oma/slopes >.oma/slopes.txt
scripts/capped.sh python3 problems/mse-3099983/cycles.py <.oma/slopes.txt
```

The 18,019 slopes gave 149,119 retained edges and 188,737 distinct
vertices before the unit test. One vertex allowed the unit extension.
Across 80,013 choices of middle edge and additional neighbours, 364
passed at least one cross test. No orientation of an extra row admitted
two distinct extra columns for the same middle edge. This excludes the
searched family only. An arbitrary grid need not have a zero corner or
a reciprocal middle rectangle.

## Fixing only one gap

The [one-gap search](gaps.cpp) excludes a 5×5 integer grid containing
any of **41 particular pairwise differences** on either side. The
differences are taken from the two lists of squared roots in
[the original examples](anchors.py) and the first row and first column
of the 4×5 table above. No second pair is fixed. Other labels have no
imposed size cutoff.

Translate the two fixed rows to 0 and D. All possible columns are
squares u² such that u² + D is square. Use the factor pairs of D to
list them in increasing order. For each possible smallest selected
column u² and each larger column v², list every nonnegative w for
which w² + (v−u)(v+u) is square. This time the resulting row label is
w² − u², which can be negative. A given w identifies one row and its
list of compatible larger columns. Discard the original two rows.
A 5×5 grid exists for this D exactly when three remaining lists share
at least four larger columns. For the reverse implication, translate
the minimum row to zero. The new column labels are nonnegative since
the corresponding sums were squares.

The full difference of column squares need not fit in 64 bits. Both
v−u and v+u are at most D because each original root is at most D/2.
The code factors them separately, and uses 128-bit unsigned integers
for their product and the extra roots. The smaller divisor is at most
D, so pruning larger partial divisors loses nothing. Before searching,
the program compares its factor enumeration for gaps 1 through 500
with direct square tests.

Over the 41 gaps there were 27,526 extra rows compatible with a chosen
minimum and at least four larger columns, counting across all choices
of gap and minimum. Only 35 pairs shared at least four larger columns.
Each shared exactly four. No triple passed. The [Python check](rectangles.py)
reconstructs all 20 squares for each of those 35 rectangles. Moving the
least row to zero and dividing the labels by the square of the gcd of
all roots leaves eight distinct rectangles.

## Exchanging a column for a row

For each rectangle, omit each of its five columns in turn. Use the
[factorization for rational extensions](#rational-extensions) on the
other four, choosing two roots of the same parity so the difference
of their squares is divisible by four. Search every new row x/d² whose
roots have reduced denominator d ≤ 10,000. The original four rows
must reappear. If the omitted column also works, clearing denominators
gives a 5×5 solution. Otherwise, add the row, clear denominators,
transpose, normalize and repeat for every previously unseen rectangle.

Exactly ten normalized rectangles occur. With the zero-based numbering
printed by the program, the possible moves form the chains
3 ↔ 2 ↔ 4 ↔ 0, 6 ↔ 8 and 7 ↔ 9, with 1 and 5 isolated. The two
new rectangles come from moves with denominators 17 and 19. For
example, from the table above omit the column 286104² and add
231815001600/19² to the row set. After clearing denominators and
transposing, the first row of roots is 28728, 482328, 1040193,
1790712, 4646488. Its only move goes back to the original table.

Thus even arbitrarily many such exchanges with the per-step denominator
bound cannot complete a grid starting here. This leaves other starting
gaps and larger denominators open. These are computational exclusions
outside Lean.

```sh
scripts/capped.sh g++ -std=c++20 -O3 -Wall -Wextra -Werror problems/mse-3099983/gaps.cpp -o .oma/gaps
scripts/capped.sh .oma/gaps > .oma/gaps.txt
scripts/capped.sh python3 problems/mse-3099983/rectangles.py < .oma/gaps.txt
```
