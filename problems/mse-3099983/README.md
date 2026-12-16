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
