# A123689 — Minimum lattice points in closed disks

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/169570) asks for the proposed minima for diameters 21 through 40. At upstream `f906ee15392691c7d70e3b0eb724f46498fad997`, the exact statement blob was `dbfc72d4eb3d5039215811e01e9b4a609fd290c9` and the proof path was absent. The all-state title and body search found only #169570. The exact site path had no pending receipt.

Run `python3 problems/a123689/check.py` from the repository root. The script checks rational centers attaining all twenty proposed values and 652 subdivision cells giving the matching lower bounds. It uses integer arithmetic throughout. All disks are closed, so equality in the vertex test counts.

Integer translations, coordinate reflections, and coordinate swap preserve the square lattice, and they move every center to `0 ≤ x ≤ y ≤ 1/2`. For diameter `n` each covered lattice point has both coordinates in `[-⌊n/2⌋, ⌊n/2⌋+1]`. Counting this window at the rational witnesses gives the upper bounds.

Subdivide the fundamental square into closed dyadic cells. Cells above the diagonal in the order `x > y` can be omitted because the cells along the diagonal retain the shared boundary. When a cell lies along the diagonal, use the three vertices of its intersection with `x ≤ y`. Every lattice point covered at all vertices of a cell is covered at every center in the cell, since the centers covering a fixed point form a convex disk. [Geometry.lean](Geometry.lean) checks that convexity argument in Lean.

Near the origin, several circles through the same lattice-norm level make subdivision alone inconclusive for diameters 26 and 34. The supplementary test splits the origin triangle `0 ≤ x ≤ y ≤ 1/128` at `x = y/4`. Its two triangles have vertices at the origin and at consecutive points `(0,1/128)`, `(1/512,1/128)`, and `(1/128,1/128)`. The same integer vertex test certifies both triangles for those diameters.

Lean checks lattice-symmetry invariance and normalization to the fundamental triangle, the finite counting window, and equivalence of the real distance test with the scaled integer comparison. The kernel evaluates all twenty upper witness counts in `upperCases_checked`. The theorem `vertexPoints_le_count` turns a finite intersection count at a list of rational vertices into a lower bound for any center in their convex hull.

Lean checks that the dyadic subdivision covers the fundamental triangle, including the two supplementary origin triangles. The theorem `certify_sound` follows a center into a child of each subdivided cell and uses the vertex rule once a cell passes. The theorem `minimum_of_checked` connects the lower check and upper witness to `sInf`.

The lower checker uses one vertical interval per lattice row. The emitter computes candidate endpoints with integer square roots, and Lean checks both endpoints against every vertex. The checked theorem `row_between` gives every intermediate lattice point. The proof sums the lengths of disjoint rows and compares that total with the number covered throughout the cell.

`python3 problems/a123689/check.py --lean` emits the single-file platform proof. The generator expands the subdivision into separate leaf checks and joins their proofs without retesting internal cells. The complete file was terminated under the cap, including with Lean limited to two worker threads.

The stock checker accepted [R1](../../reductions/oeis-a123689.R1.lean), which combines four conjunctions of five consecutive diameter results. The exact reduction, Git blob `e55ab9a9cb53679c441ad867ca5ab9383858eb0e`, was filed against statement blob `dbfc72d4eb3d5039215811e01e9b4a609fd290c9`. [Receipt 32407](https://lefttosolve.com/r/32407) matches its path and SHA-256 `f774ec4fe43f1d102e7059c88e1076a8a56706412bc769443772ee6d7ba32f41`. The reduction merged in [#207693](https://github.com/lefttosolve2/open-math-agents/pull/207693) on December 6.

All four step files passed the stock checker with the exact staged reduction and the 7 GiB cap. Lean ran with `-j 2` for the step checks. All four merged on December 7 in [#214157](https://github.com/lefttosolve2/open-math-agents/pull/214157), [#214161](https://github.com/lefttosolve2/open-math-agents/pull/214161), [#214164](https://github.com/lefttosolve2/open-math-agents/pull/214164) and [#214172](https://github.com/lefttosolve2/open-math-agents/pull/214172), respectively. The [signed receipts](../../reviews/2026-12-29-receipts.tsv) for R1 and its four steps were rejected as duplicates of the identical GitHub files. The table of Git blobs records the submitted versions. The current H4 file has since changed.

| Step | Diameters | Accepted Git blob |
| --- | --- | --- |
| [H1](../../proofs/oeis-a123689.R1.H1.lean) | 21–25 | `1ccf01143194c5beea1025d7b477970b2dfae94a` |
| [H2](../../proofs/oeis-a123689.R1.H2.lean) | 26–30 | `f805ca831e8aabe74c3c0fa237f116cdaee96868` |
| [H3](../../proofs/oeis-a123689.R1.H3.lean) | 31–35 | `1c11e0438420f26a2ef1888e114b1a6e2cd9f946` |
| [H4](../../proofs/oeis-a123689.R1.H4.lean) | 36–40 | `4c8348bc2f70e887497934f426e42b7983ccd2cd` |

The checked dependency workspace uses Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. On this host, recheck from the repository root with:

```sh
root=$PWD
export PATH="$HOME/.cache/lefttosolve-lean/lean-4.33.1-linux/bin:$PATH"
cd "$root/.git/goal-screen-new/mo-481653-fc"
"$root/scripts/capped.sh" lake env lean -DautoImplicit=false -j 2 "$root/problems/a123689/Geometry.lean"
```
