# MO 242171 · A disk configuration beyond the line construction

[The question](https://mathoverflow.net/questions/242171) asks whether two disjoint finite planar sets of diameter at most one can always be mapped to two sets of diameter at most one while reversing the threshold test on every cross pair. This is the bipartite complementation conjecture of [Atminas and Zamaraev](https://arxiv.org/abs/1602.08148).

**There is a 9 by 46 example for which the line construction is impossible, yet the desired map exists.** Both conclusions are proved in Lean. The example meets every premise of the remaining large case H2 of [reduction R1](https://github.com/lefttosolve2/open-math-agents/blob/097afdcb4cc755a1343de596a4612a62ebf639ad/reductions/mo-242171.R1.lean). It rules out a proof that all instances admit line scores. The general question remains open.

## What is checked

[Pappus.lean](Pappus.lean) gives four arrays of integer coordinate pairs. Divide each coordinate by $10^{14}$. The input has rows A and columns B. The output has rows C and columns E. The $i$th bit of column code $j$ is 1 exactly when A[i] and B[j] are within one unit. Every comparison is strict. The 414 cross pairs switch sides, and each of the four arrays has diameter less than one.

[Plane.lean](Plane.lean) converts these checks to the Euclidean metric. Its definitions of the plane and diameter follow the [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/097afdcb4cc755a1343de596a4612a62ebf639ad/statements/mo-242171.lean). The distance calculation follows R1's `cartesian_square`.

| Lean theorem | Conclusion |
| --- | --- |
| `Pappus.meets` | One pair of sets satisfies all R1.H2 premises and its conclusion together. |
| `Pappus.input` | Disjoint input sets of sizes 9 and 46, each of diameter at most one. |
| `Pappus.reduced` | Neighborhoods are distinct on both sides. Column 10 has no complementary column. |
| `Pappus.noLine` | The strict score inequalities of R1 have no real solution. |
| `Pappus.pattern` | Every input described by a submatrix of these codes, even with repeated rows and columns, admits a map. |
| `Pappus.transform` | A single function on the plane reverses the threshold for this input and preserves both diameter bounds. |

The column count attains the bound $1+9+\binom92$ in R1. For the submatrix result, assign each input point a row or column label. Map it to the corresponding C or E point, respectively. Disjointness guarantees a single function works, and repeated labels may share an image.

## Why the scores are impossible

Suppose the score $a_i+b_j+u_i v_j$ is positive for each 1 and negative for each 0. Negate both $u$ and $v$ if necessary to ensure $u_0\le u_8$. For every cut between consecutive rows there are columns with the prefix and its complement. Comparing their scores on rows 0 and 8 orders their $v$ values strictly. The same comparison on the two rows at the cut gives $u_i<u_{i+1}$.

Now put $D_{ijk}=(u_j-u_i)(a_k-a_i)-(u_k-u_i)(a_j-a_i)$. A column reading 101 on $i<j<k$ puts the middle point below the chord through the others, so $D_{ijk}>0$. A column reading 010 gives the opposite sign. These deductions are `valley` and `peak`.

The certificate in `oriented` has 18 three-term determinant identities, each checked by polynomial expansion. After choosing signs each has the form $xy=zw+rt$ with $z,w,r,t$ positive. Thus $0<zw<xy$. Multiply all 18 inequalities. Each signed determinant has the same multiplicity on the two sides. Lean checks the rearrangement by associativity and commutativity, giving a contradiction.

## Finding the example

Start with two triples on parallel lines and the three Pappus intersections of the opposite connectors. The resulting nine points have nine special collinear triples. Represent each row by the upper boundary of a unit disk. For a test column at $(t,h)$, the boundary height is $y_i+\sqrt{1-(t-x_i)^2}$. Close to the top of a disk the common quadratic term can be removed, leaving a line approximation. The higher terms let the nine near-concurrences split in a sign pattern forbidden to lines.

A numerical solver perturbed the row centers. Sampling between successive crossings and between consecutive heights supplied column masks. A linear program on the multiplicities of signed determinants selected the cancelling identities. For the complementary configuration, simply reversing the initial heights did not suffice. A projective change of the starting Pappus configuration before perturbation gave the complementary masks. Only the rounded integer coordinates and algebraic certificates enter the proofs.

## Reproduction

From the repository root with the local Lean 4.33.1 mathlib environment, run

```sh
export PATH="$HOME/.cache/lefttosolve-lean/lean-4.33.1-linux/bin:$PATH"
repo=$PWD
d=$repo/problems/mo-242171
o=$(mktemp -d)
cd "$HOME/.cache/lefttosolve-lean/mathlib"
"$repo/scripts/capped.sh" lake env lean -j4 -R "$d" -o "$o/Pappus.olean" "$d/Pappus.lean"
"$repo/scripts/capped.sh" lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean -j4 "$2/Plane.lean"' _ "$o" "$d"
```

All printed axiom reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. These files establish a special case and an obstruction. Neither claims `OMA.solution`.
