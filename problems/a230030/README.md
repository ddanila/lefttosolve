# A230030 · Classification with at most five terms

[OEIS A230030](https://oeis.org/A230030) asks whether David Radcliffe's
family accounts for all terms after the first five. The
[upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a230030.R1.lean)
verifies membership. Desk notes 574065 and 2407975 report bounded
coefficient searches and the obstruction for cubics, respectively.

**Result.** Suppose $F\in\mathbb Z[X]$ has constant coefficient 1 and
at most five nonzero terms. Suppose $F(5^j)^2$ has only digits 0 and 1
in base five for arbitrarily large positive integers $j$. Then $F=1$ or
$$
 F(X)=P(5^s X^m),\qquad
 P(Y)=1+3Y-4Y^2+15Y^3+25Y^4,
 \qquad s\ge0,\quad m\ge1
$$
for integers $s,m$. There is no degree or coefficient bound.
This leaves isolated solutions, other constant coefficients and denser
families unresolved. It does not prove the OEIS enumeration.

[Lean](Rigidity.lean) checks the lifting theorem and several finite
residue lemmas. The argument connecting them is on paper. The extension
from quartics to arbitrary exponents uses [a Python calculation](edges.py).

## Separate the blocks

Call an integer good if every digit, read as $\lfloor x/5^i\rfloor$
modulo 5, is 0 or 1. Negative integers eventually have digit 4.
Every coefficient of $F^2$ is good. Indeed, read the first block modulo
$5^j$ for arbitrarily large $j$. This proves goodness of the constant,
which for large $j$ occupies less than one block. Strip it off and repeat.
Conversely, sufficiently separated good coefficients work. Goodness is
unchanged by removing factors of 5.

## The lower edges

For each nonzero coefficient $a_i$ plot $(i,v_5(a_i))$. On a lower
convex hull edge record the units $a_i/5^{v_5(a_i)}$ modulo 5, keeping
their exponents. The square of this polynomial over the field of five
elements has all coefficients in $\{0,1\}$. Indeed, at each sum of two
edge exponents the common valuation of the corresponding products is
minimal by the supporting line inequality. All off-edge products have
strictly higher valuation. The digit at that minimum is exactly the
residue sum, including when it vanishes.

Translate the edge to start at zero and divide by its initial unit, whose
square is 1. A two-term edge is impossible since its middle coefficient
would be $\pm2$. The full list, up to multiplying all exponents by a
common integer, is

| Terms on edge | Polynomial modulo 5 |
| --- | --- |
| 3 | $1+3X+X^2$ |
| 4 | $1+3X+3X^2+X^3$ |
| 5 | none |

Here is why a finite check suffices. Normalize the last exponent to 1.
Keep the same equalities and strict order among all pair sums, including
doubles. Replace each strict comparison by a gap of at least $\delta$.
Maximize $\delta\ge0$ over the interior exponents in $[0,1]$.
This compact polytope has a vertex with positive optimum. The order of
the doubles preserves strict order of the exponents. Each active row has
integer entries and squared norm at most 7. A difference of pair sums
has squared norm at most 6 unless it compares two doubles, in which
case divide that row by 2 **before** imposing the gap. The extra column
for the gap adds at most 1. With at most four variables, Hadamard's
bound gives determinant at most 49 in absolute value. Cramer's rule
therefore gives an integer realization with last exponent at most 49
after clearing denominators. An equally spaced realization with three
or four terms forces the same spacing in the original by the preserved
pair equalities.

The script checks those supports after removing common factors.
The second coefficient must be 3 by the first mixed product. Its
square is 4 modulo 5, so twice its exponent must also occur to supply
a second summand. Reverse and normalize for the other end. For quartics
alone, Lean's `edge` checks all positions 0 through 4, including zeros.

## A single edge is impossible

Write $m$ for the spacing on the edge. Any extra terms above the
line must lie at indices not divisible by $m$. If there are any, take
those of least positive vertical distance from the line. In twice the
product of these terms and the edge, every coefficient must again be
0 or 1 modulo 5 after stripping the indicated powers of 5. Edge-edge
terms have indices divisible by $m$, and two off-edge terms have
strictly larger total distance.

There are at most two extra terms. If the first selected unit is $B$,
then $2B=1$ forces $B=3$. At the next position one spacing later the
residue $6B=3$ fails unless another selected unit occurs exactly there.
In that case the edge has three terms, and the last product forces the
second unit to be 3 as well. The offending residue becomes $3+1=4$.
This also explains the finite `oddTerms` check for quartics.

Thus all terms are on the edge. With $s$ the valuation at index $m$,
substitute $Y=5^sX^m$. For three terms the normalized coefficients
are $1,3+5r,1+5u$. The second digits of the four nonconstant square
coefficients are
$1+2r,2+6r+2u,1+2r+6u,2u$ modulo 5. Lean's `flat` excludes this.
For four terms the script checks all 125 lifts of $1,3,3,1$ modulo 25.
None works.

## Two edges force the known family

Each edge needs at least three terms, so there are exactly two edges
of three terms each. Their exponents are $0,m,2m,2m+n,2m+2n$ with
successive units $1,3,1,3,1$ by the table or `shortEdge`.
If $m\ne n$, the sum $m+(2m+n)$ comes only from this pair up to order.
Its square coefficient has leading unit $2\cdot3\cdot3=3$ modulo 5,
which is impossible. Thus $n=m$.

Write $s$ for the first valuation increment and $h>0$ for the increase
in the increment on the second edge. In $Y=5^sX^m$ the polynomial is
$$
 1+bY+cY^2+tdY^3+t^2eY^4,\qquad t=5^h.
$$
After stripping powers of $t$, the eight nonconstant square coefficients
give exactly `SquareDigits b c d e t`. The initial residues are
$(3,1,3,1)$. Lean's `rigidity` rules out $25\mid t$ using the second
digits of the first four coefficients. For $t=5$ it proves by induction
that $(b,c,d,e)=(3,-4,3,1)$ modulo every power of 5, hence over the
integers. Conversely the stripped coefficients are
$6,1,6,156,6,1,6,1$, all good. This proves the claimed classification.

## Reproduction

Run `scripts/capped.sh python3 problems/a230030/edges.py` from the repo.
With the repository's Lean 4.33.1 mathlib environment, run
`lake env lean -j4 /absolute/path/to/problems/a230030/Rigidity.lean`
under the same cap. The file prints the axiom dependencies of all five
public results. This is supplementary research without an upstream
solution declaration.
