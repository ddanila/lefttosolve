# A123689 — Minimum lattice points in closed disks

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/169570) asks for the proposed minima for diameters 21 through 40. At upstream `f906ee15392691c7d70e3b0eb724f46498fad997`, the exact statement blob was `dbfc72d4eb3d5039215811e01e9b4a609fd290c9` and the proof path was absent. The all-state title and body search found only #169570. The exact site path had no pending receipt.

Run `python3 problems/a123689/check.py` from the repository root. The script checks rational centers attaining all twenty proposed values and 652 subdivision cells giving the matching lower bounds. It uses integer arithmetic throughout. All disks are closed, so equality in the vertex test counts.

Integer translations, coordinate reflections, and coordinate swap preserve the square lattice, and they move every center to `0 ≤ x ≤ y ≤ 1/2`. For diameter `n` each covered lattice point has both coordinates in `[-⌊n/2⌋, ⌊n/2⌋+1]`. Counting this window at the rational witnesses gives the upper bounds.

Subdivide the fundamental square into closed dyadic cells. Cells above the diagonal in the order `x > y` can be omitted because the cells along the diagonal retain the shared boundary. When a cell lies along the diagonal, use the three vertices of its intersection with `x ≤ y`. Every lattice point covered at all vertices of a cell is covered at every center in the cell, since the centers covering a fixed point form a convex disk. [Geometry.lean](Geometry.lean) checks that convexity argument in Lean.

Near the origin, several circles through the same lattice-norm level make subdivision alone inconclusive for diameters 26 and 34. The supplementary test splits the origin triangle `0 ≤ x ≤ y ≤ 1/128` at `x = y/4`. Its two triangles have vertices at the origin and at consecutive points `(0,1/128)`, `(1/512,1/128)`, and `(1/128,1/128)`. The same integer vertex test certifies both triangles for those diameters.

Lean checks lattice-symmetry invariance and normalization to the fundamental triangle, the finite counting window, and equivalence of the real distance test with the scaled integer comparison. The kernel evaluates all twenty upper witness counts in `upperCases_checked`. The theorem `vertexPoints_le_count` turns a finite intersection count at a list of rational vertices into a lower bound for any center in their convex hull.

Lean checks that the dyadic subdivision covers the fundamental triangle, including the two supplementary origin triangles. The theorem `certify_sound` follows a center into a child of each subdivided cell and uses the vertex rule once a cell passes. The theorem `minimum_of_checked` connects the lower check and upper witness to `sInf`.

The lower checker now intersects one vertical interval per lattice row. Integer square roots propose endpoints, and Lean checks both endpoints against every vertex. The checked theorem `row_between` gives every intermediate lattice point. The proof sums the lengths of disjoint rows and compares that total with the number covered throughout the cell. The compiled evaluator returns true for all twenty lower bounds.

`python3 problems/a123689/check.py --lean` emits the single-file platform proof. The generator expands the subdivision into separate leaf checks and joins their proofs without retesting internal cells. The kernel accepted the complete diameter-28 minimum with this split. It also checked the exact statement assembly given the lower check for all diameters. The full stock-checker run was terminated under the cap, so the generated proof has not been filed.

Next generate the proposed interval endpoints in Python. Use their existing Lean endpoint and disjointness checks so the kernel need not evaluate the square-root search. Check the resulting single file with the stock checker before filing. A reduction into smaller groups remains an option if the direct proof still exceeds the cap.

The checked dependency workspace uses Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. On this host, recheck from the repository root with:

```sh
root=$PWD
export PATH="$HOME/.cache/lefttosolve-lean/lean-4.33.1-linux/bin:$PATH"
cd "$root/.git/goal-screen-new/mo-481653-fc"
"$root/scripts/capped.sh" lake env lean -DautoImplicit=false -j 2 "$root/problems/a123689/Geometry.lean"
```
