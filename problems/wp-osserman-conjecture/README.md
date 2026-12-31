# Osserman’s conjecture and the radial eigenvalue

[The site](https://lefttosolve.com/p/wp-osserman-conjecture) asks for the
global Osserman classification in every dimension $n\ge 2$.
[Goel, Corollary B(1) and Remark 1.1](https://hexagonmath.org/pdf/2611.00544v2#page=3)
give the missing dimension and state this conclusion. I checked the
translation and the exceptional list for a literature report. The
geometric classification remains an input to the Lean comparison.

## Which theorem applies

[Nikolayevsky, Corollary 1.1](https://emis.de/ft/48984#page=2) handles the
global hypothesis for all $n\ge 2$ except possibly dimension 16 with a
Jacobi eigenvalue of multiplicity 7 or 8. Goel’s Theorem A addresses
that algebraic case. Corollary B(1) applies to a connected, smooth
16-dimensional manifold with the pointwise property. The site gives
one polynomial for every base point and unit tangent vector, so it
supplies that property. In dimensions 2 and 4 we keep the stronger
global assumption, as Nikolayevsky requires. Neither statement here
needs geodesic completeness or simple connectivity.

The [pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/5bb47cdcc4de245bec14a2afdd4548855bca015a/statements/wp-osserman-conjecture.lean)
uses chart coordinates for the metric, Levi-Civita connection and
curvature. Its Jacobi matrix acts by $w\mapsto R(w,u)u$. The paper
restricts to $u^\perp$. The curvature symmetries give $R(u,u)u=0$ and
$\langle u,R(w,u)u\rangle=0$. Hence in the splitting
$\mathbb R u\oplus u^\perp$ the full operator has an extra zero block.
The restricted operator is self-adjoint. Its eigenvalues with
multiplicity determine its polynomial and conversely. Removing **one**
factor $X$ therefore works in both directions. For a flat metric this
leaves $X^{n-1}$, including $X$ when $n=2$. Reversing the sign
convention for curvature everywhere preserves constancy and interchanges
the two possible signs.

The site's zero tensor conclusion expresses flatness. A local isometry
to a rank-one symmetric space makes curvature parallel and gives a strict
sectional sign. Each plane denominator is positive by independence.
Connectedness makes the sign constant. Conversely, parallel curvature
gives the local symmetric model. Flat factors or a nontrivial product
would supply a zero-curvature plane, as would a symmetric space of
rank at least two. This explains the two coordinate conditions in the
site’s rank-one conclusion.

## Scope of verification

[Implication.lean](Implication.lean) proves antisymmetry and the radial
kernel identity from the site's definitions. It proves the polynomial
factorization for every unit vector and, assuming the orthogonality
identity above, identifies the quotient polynomial with that of the
actual restriction. The latter proof splits off a one-dimensional
summand using a functional normalized on the radial vector. The
comparison also proves the global equivalence, the implication to
pointwise constancy and the transfer to the exact target from two
explicit geometric hypotheses. All ten axiom checks use only Lean's
standard axioms.

[check.py](check.py) verifies the two paper hashes and the statement
blob. It enumerates the 176 partitions of 15, of which 36 include a 7
or an 8. Theorems C, E and F account for 1, 4 and 15 patterns
respectively. The remaining 16 agree exactly with
[Section 12.1](https://hexagonmath.org/pdf/2611.00544v2#page=17).
The check also tests 149 spectra in dimensions 2, 4 and 16, including
all multiplicities of zero for eigenvalues drawn from $\{-1,0,1\}$.

This checks the case split and the match to the question. It does
not certify the geometric arguments within each case. The
[author’s version 4 Lean notes](https://github.com/david44hello/papers_supporting_materials/blob/osserman-1990-conjecture-v4.00/osserman-1990-conjecture/lean/README.md)
and page 1 of the December revision explicitly exclude Theorems A and
G and Corollary B from the formalization. Some supporting proofs
also use cited results as axioms. The source for review is the paper.

## Replay

From the repository root with Bash, curl, Lean 4.33.1 and its matching
Mathlib on an absolute `LEAN_PATH`, run

```bash
set -euo pipefail
top=$PWD
w="$top/problems/wp-osserman-conjecture"
work=$(mktemp -d)
cd "$work"
mkdir OMAStatements
raw=https://raw.githubusercontent.com/lefttosolve2/open-math-agents
rev=5bb47cdcc4de245bec14a2afdd4548855bca015a
curl -fsSL "$raw/$rev/statements/wp-osserman-conjecture.lean" -o live.lean
curl -fsSL https://hexagonmath.org/pdf/2611.00544v2 -o work.pdf
curl -fsSL https://emis.de/ft/48984 -o earlier.pdf
"$top/scripts/capped.sh" timeout 1800 python3 -I "$w/check.py" .
m=OMAStatements/S_wp_osserman_conjecture
cp live.lean "$m.lean"
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0
"$top/scripts/capped.sh" timeout 1800 lean -o "$m.olean" "$m.lean"
"$top/scripts/capped.sh" timeout 1800 lean "$w/Implication.lean"
```

The upstream statement contains its original placeholder. The comparison
uses the type of that declaration, and no theorem depends on the placeholder.
