# A261177 · A global maximum for the 6 × 6 Delacorte problem

**The maximum is 21,350. Exactly 7,680 labelled boards attain it**, counting rotations and reflections separately. This is a computer-assisted result. The exhaustive argument is implemented twice, in [C++](six.cpp) and [Python](check.py). [Lean](Moments.lean) checks the general score identity used by both programs. The search itself is outside Lean.

[OEIS A261177](https://oeis.org/A261177) lists contest records and describes the terms beyond side five as conjectural. The [upstream R1 reduction](https://github.com/lefttosolve2/open-math-agents/blob/d58ce7cdbf5a3f664582840cdcfbef15bcd9790a/reductions/oeis-a261177.R1.lean) already contains the lower certificates, including `lower_6`. The [remaining H3](https://github.com/lefttosolve2/open-math-agents/blob/d58ce7cdbf5a3f664582840cdcfbef15bcd9790a/reductions/oeis-a261177.R1.H1.R1.lean) requires Lean upper bounds for sides five through eight. Sides seven and eight remain unresolved here.

One maximizing board returned by the search is

```text
30 12  8  9 35 18
16 17  3  5  4 28
22  1 19 23 13 33
21 25 29 31  2 10
14 26 11  7 34 32
36 20 27  6 15 24
```

## From pair distances to a budget of 32

Let $N=n^2$. If label $i$ occupies row $r$ and column $c$ starting at zero, put
$u_i=(2r-n+1,2c-n+1)$. Write $m_d=\lfloor N/d\rfloor$ and $U_d=\sum_{d\mid i}u_i$ with labels from 1 to $N$. The score $S$ sums the gcd times the squared distance in the original coordinates over unordered pairs. The centered totient formula used by @thehalvo on the Left to Solve desk gives

$$
4S=\sum_i w_i\|u_i\|^2 - \sum_{d\le N/2}\varphi(d)\|U_d\|^2,
\qquad w_i=\sum_{d\mid i,\ d\le N/2} m_d\varphi(d).
$$

Indeed $\gcd(i,j)=\sum_{d\mid i,\ d\mid j}\varphi(d)$. For each divisor the sum of squared distances is the number of vectors times the sum of squared lengths minus the squared length of their sum. Singletons contribute zero. Lean's `Delacorte.centered_score` proves the identity before dropping singleton terms, including the natural-number division by two in the original ordered sum.

For side six, subtract the following price from the radial contribution of each label, according to its seat. Every board pays exactly the same total, so we add it back once.

| Squared length | 2 | 10 | 18 | 26 | 34 | 50 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Price | 0 | 288 | 816 | 1,440 | 2,192 | 4,048 |

For $d=1,\ldots,7$, replace $\|U_d\|^2$ by its lower bound $2(m_d\bmod 2)$ because both coordinates of every vector are odd. Keep the remaining penalties exactly. The resulting expression splits into independent components if distinct components may reuse seats.

| Labels in component | Divisors charged | Upper bound after seat prices |
| --- | --- | ---: |
| 8, 16, 24, 32, 9, 18, 27, 36, 12 | 8, 9, 12, 16, 18 | 15,468 |
| 10, 20, 30, 15 | 10, 15 | 7,144 |
| 11, 22, 33 | 11 | 1,996 |
| 13, 26 | 13 | 852 |
| 14, 28 | 14 | 2,756 |
| 17, 34 | 17 | 1,140 |

Each remaining label is optimized independently by trying the 36 seats. Adding all bounds and the seat prices, then subtracting the parity penalties, gives **85,432**. Thus any board scoring at least 21,350 can lose at most $85432-4\cdot21350=32$ from these independent bounds. Every component loss and every extra penalty is nonnegative.

## Exhaustion

The C++ checker enumerates injective placements of each component of at most four labels. For the nine-label component it enumerates the multiples of 8 with 24 fixed, and the multiples of 9 with 36 fixed. In each table retain the maximum for each fixed position and all placements within 32 of that maximum. The middle triple 12, 24, 36 pays the penalty for 12 and adds only the radial contribution less price for label 12. The two endpoint labels have already paid. Maximizing the middle expression plus both conditional maxima gives the first table bound. The total loss is the sum of the middle loss and both conditional losses. Hence dropping a placement with any single loss above 32 is safe even if the maximizing placements overlap.

The final search joins the tables, rejecting overlapping seats and charging the remaining centroid penalties as their last labels arrive. Divisor 1 has sum zero. Labels 1, 19, 23, 29 and 31 have gcd 1 with every other label and can be assigned arbitrarily to the last five seats. The code checks the label partition and recomputes every surviving score by the original pair sum.

For symmetry, the vector of label 24 must satisfy $0<x\le y$ after a suitable square symmetry. The checker finds 16 completions and all tie the record. The separate Python run uses **all orientations** and finds 64 completions before permuting the five free labels. This gives $64\cdot5!=7680$ without assuming a common symmetry orbit size.

## Independent calculation

[check.py](check.py) uses a different search. For a label $i$, add every current table involving $i$ to obtain $F(i,z)$, where $z$ assigns the other seats in those tables. Replace them by $G(z)=\max_i F(i,z)$ over all seats, allowing collisions. Store the loss $G(z)-F(i,z)$. Repeating in reverse search order reduces all tables to constants. For any assignment, subtracting all stored losses restores the original priced expression by telescoping. In forward order each loss is available as soon as its label is placed. The checker enforces injectivity, the loss budget and the remaining centroid penalties, then evaluates the direct score of each survivor. The largest table has four indices. The integer arrays use signed 64-bit entries. Even summing absolute values of all terms for side six is below $10^8$ by $m_d\le36$, $\varphi(d)\le18$, $\|u_i\|^2\le50$ and the price table.

| Side | Maximum | Arrangements before free-label permutations |
| ---: | ---: | ---: |
| 2 | 10 | 4 |
| 3 | 180 | 16 |
| 4 | 1,392 | 64 |
| 5 | 6,149 | 96 |
| 6 | 21,350 | 64 |

## Upper bounds for larger boards

[bounds.py](bounds.py) verifies [integer prices](prices.json) in units of 1/10000. It groups seats by sorted absolute coordinates. Each group has a fixed multiplicity. For a given pair of such classes it enumerates the possible classes of their sum by varying the signs and order of the second vector. The smallest squared length of the sum is the squared distance between the sorted nonnegative representatives, by choosing opposite signs and matching the larger components.

For sides seven through thirteen keep all penalties for groups of two through five multiples. For smaller boards retain the cutoff of four used by the exhaustive search. Each group with four or five labels absorbs the penalty for its two even multiples. Form the incidence graph of labels and the remaining groups. The verifier checks it is a forest. For each subtree the table fixes the parent label's seat class and maximizes over its descendants. Distinct children can be oriented independently about the parent because collisions are allowed and a square symmetry can send a representative of its class to any specified seat in that class. For a group of four or five, first sum the even and odd multiples separately and charge the nested penalty on the even pair. In a group of five, the odd side contains three labels. When the parent belongs to that triple, combine its two partners first so the parent seat remains fixed. Then minimize the length of the sum of the two resulting vectors. Summing the component maxima, restoring the fixed prices and deducting the unused parity bounds gives the following ceilings after division by four and rounding down.

| Side | Record | Radial sorting with parity alone | With prices | Gap |
| ---: | ---: | ---: | ---: | ---: |
| 7 | 57,192 | 57,400 | 57,242 | 50 |
| 8 | 137,617 | 138,004 | 137,672 | 55 |
| 9 | 298,864 | 299,686 | 299,092 | 228 |
| 10 | 593,378 | 594,674 | 593,608 | 230 |
| 11 | 1,101,739 | 1,104,084 | 1,102,254 | 515 |
| 12 | 1,936,342 | 1,940,064 | 1,937,052 | 710 |
| 13 | 3,216,080 | 3,221,808 | 3,217,704 | 1,624 |

[check_bounds.py](check_bounds.py) checks every component maximum on sides seven and eight by retaining both signed coordinates through every addition. It uses the same component decomposition and prices. Both calculations allow seat reuse, so neither establishes that a board attains the ceiling.

[optimize.py](optimize.py) optionally generates prices by linear programming. A maximizing placement for each component supplies a constraint on its maximum as a function of prices. The exact verifier recomputes all maxima from the rounded prices, so the validity of the bounds is independent of convergence or numerical tolerances.

## Reproduction

Run from the repository root, one job at a time. The Python cross-check needs NumPy. The price verifier uses the standard library only. The optional generator needs SciPy.

```sh
scripts/capped.sh g++ -O3 -std=c++20 -Wall -Wextra -Werror problems/a261177/six.cpp -o .oma/six
scripts/capped.sh .oma/six
scripts/capped.sh python3 problems/a261177/check.py
scripts/capped.sh python3 problems/a261177/bounds.py
scripts/capped.sh python3 problems/a261177/check_bounds.py
```

Run `lake env lean -j4 /absolute/path/to/problems/a261177/Moments.lean` under the same cap in the Lean 4.33.1 mathlib environment. The axiom report for `centered_score` lists only `propext`, `Classical.choice` and `Quot.sound`.
