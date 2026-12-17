# A337366 · Three cubes for products of composite numbers

[Altug Alkan's conjecture I](https://oeis.org/A337366) asks whether the
product of the first n composite numbers is a sum of three nonnegative
cubes for every n except 1. The empty product is 1.

## Exact criterion

The [reduction](../../reductions/oeis-a337366.R1.lean) proves an equivalence
for every positive integer N. Try the smallest root z with 3z³ ≤ N and
each positive divisor d of N − z³. Put q = (N − z³)/d and take the integer
square root w of ⌊(4q − d²)/3⌋, with negative differences truncated to zero.
Accept precisely when

    w + 2z ≤ d    and    d² + 3w² = 4q.

For x ≥ y ≥ z the divisor is x + y and w is x − y. Conversely, the equality
forces d and w to have the same parity. The two missing roots are
(d + w)/2 and (d − w)/2. The inequality makes both at least z.
If a product is an earlier eligible product times t³, multiply each earlier
root by t. Strong induction removes all such cases from H2.

## Explicit certificates

The [Lean file](../../proofs/oeis-a337366.R1.H1.lean) checks every required
index through 48 and individual examples at 50, 51, 52, 54 and 100. The
last example comes from the OEIS entry. Lean identifies each new composite
by counting the composites below it, multiplies it into the prefix and
checks the three cubes directly against that product.

[Extension.lean](Extension.lean) adds 20 identities and proves
`CubeWindow.through72` for every required index through **72**. The kernel
checks that the composite list has the right ranks and that the cubes
sum to the actual product. The previously checked H1 is unchanged.

## The modular search

[Window.lean](Window.lean) proves that a positive target $N$ is a sum
of three nonnegative cubes exactly when the following search succeeds.

1. Choose $d$ with $N\le d^3\le4N$.
2. Solve $z^3\equiv N\pmod d$ with $0\le z<d$ and $3z^3\le N$.
3. Apply the square test above to $(z,d)$.

Indeed, order the roots as $x\ge y\ge z$ and set $d=x+y$.
Expanding the cube gives $d^3\ge x^3+y^3+z^3$, while
$4(x^3+y^3)-d^3=3d(x-y)^2\ge0$. Every residue yields at most
one candidate for the smallest root. The [witness finder](search.cpp)
factors each $d$, lifts modular roots to prime powers and combines
them by the Chinese remainder theorem. It calls the smallest root
`x` and the two larger roots `y,z`.

For smaller searches, write the product as $B g^3$ with $B$ cube-free.
Choose $t\mid g$, search for $B t^3$, then multiply each root by $g/t$.
For example at index 49 the earlier search stopped at $t=10$. At $t=18$
the new search gives

$$81016325718900\cdot18^3=171587^3+437596^3+726621^3.$$

The [replay inputs](scales.txt) give the index, $B$, the successful
scale and a terminating zero. Other scales can be inserted before zero.
A miss says nothing about untested scales. The computer search is used
only to find witnesses.

**Remaining obligation.** `CubeWindow.reduce` proves the original
conjecture assuming the modular test succeeds at every index above 72
whose product is not a cube multiple of an earlier eligible product.
This still requires an unbounded argument.

## Reproduction

From the repository root with the pinned Lean and Mathlib environment,
the upstream statement blob `e7fb41fb19` and the local R1 and H1 files:

```bash
set -e
d=$(mktemp -d .oma/cubes.XXXXXX)
mkdir "$d/OMAStatements" "$d/OMAReductions"
cp .oma/upstream-lint/statements/oeis-a337366.lean "$d/OMAStatements/S_oeis_a337366.lean"
cp reductions/oeis-a337366.R1.lean "$d/OMAReductions/R_oeis_a337366_R1.lean"
cp proofs/oeis-a337366.R1.H1.lean "$d/Small.lean"
cp problems/a337366/{Window,Extension}.lean "$d/"
export LEAN_PATH="$PWD/$d:$LEAN_PATH"
for f in OMAStatements/S_oeis_a337366 OMAReductions/R_oeis_a337366_R1 Small Window Extension; do
  scripts/capped.sh lean -j3 -DautoImplicit=false -o "$d/$f.olean" "$d/$f.lean"
done
g++ -std=c++17 -O3 -Wall -Wextra -Werror problems/a337366/search.cpp -o "$d/search"
scripts/capped.sh "$d/search" < problems/a337366/scales.txt
```

The statement contains the upstream conjecture placeholder. The three
axiom reports for the new theorems list only `propext`, `Classical.choice`
and `Quot.sound`.

## Scaling the bounded search

Revisit H2 because the modular test can run on a quotient B of the
product by any cube t³. This divides the endpoints of the interval for
d by t. A successful test lifts by multiplying all roots by t. Allowing
t = 1 preserves completeness. This gives another reduction and a finite
certificate for indices 49 through 72. The unbounded conjecture remains open.

The [scaled reduction](../../reductions/oeis-a337366.R1.H2.R1.lean)
also enforces $2z\le d$ and $d^3+4z^3\le4B$ before the square test.
The stock checker accepted it in 19 seconds and the [24 certificates](../../proofs/oeis-a337366.R1.H2.R1.H1.lean)
in 17 seconds. [Receipt 99115](https://lefttosolve.com/r/99115)
covers the reduction in [PR #297322](https://github.com/lefttosolve2/open-math-agents/pull/297322).
The reduction merged on December 17. Rechecking the certificates against
the merged reduction took 15.41 seconds. [Receipt #104274](https://lefttosolve.com/r/104274)
and [PR #309341](https://github.com/lefttosolve2/open-math-agents/pull/309341)
both match proof blob `402bf1439c5e`. H2 still requires all indices above 72.
