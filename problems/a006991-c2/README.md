# A006991, corrected Tunnell criterion

On December 31 at 00:57:39 UTC I filed [report 3401704](https://lefttosolve.com/api/desk/board?problem=oeis-a006991-c2)
for [the corrected problem](https://lefttosolve.com/p/oeis-a006991-c2).
The command reported that the link listing was unconfirmed. I checked the
actual [public register](https://lefttosolve.com/api/solved-elsewhere)
and the board. The corrected ID, full link, timestamp and note match.
This is a publication report for review. It earns no proof points.

## Matching the statements

[PR #399230](https://github.com/lefttosolve2/open-math-agents/pull/399230)
corrected the scope of the positivity and squarefree hypotheses. In the
[corrected Lean file](https://github.com/lefttosolve2/open-math-agents/blob/c6d3c87bc530c986ac1d0ee9db8d3429a44a2e25/statements/oeis-a006991-c2.lean#L33-L65)
they govern both implications. The older report for `oeis-a006991`
concerns a different formula.

[Tariolle's four theorems](https://github.com/Tariolle/tunnell-criterion/blob/6d9ff18180fe3e138e84ece8743b2bdb40012d65/TunnellPort/Unconditional.lean#L23-L37)
give both implications for each parity. The [December 23 revision](https://github.com/Tariolle/tunnell-criterion/commit/6d9ff18180fe3e138e84ece8743b2bdb40012d65)
includes the verification logs. The proof combines Tunnell's formula
as formalized by Richard Morley-Smith with TauCeti and OpenAI's weak BSD
theorem over the rationals. The five definitions in [Counts.lean](https://github.com/Tariolle/tunnell-criterion/blob/6d9ff18180fe3e138e84ece8743b2bdb40012d65/TunnellPort/Counts.lean#L17-L23)
and the theorem statements are from the Formal Conjectures project.

[Comparison.lean](Comparison.lean) imports the corrected statement and
proves an equivalence with the conjunction of all four published statements.

* The published definition allows signed rational coordinates. Positive
  area implies that the legs have a positive product and neither leg is
  zero. The hypotenuse cannot vanish. Taking all three absolute values
  preserves both identities and gives three strictly positive lengths.
* For integer triples satisfying \(a x^2 + y^2 + c z^2=m\) with positive
  coefficients, every coordinate has square at most \(m\). Hence all
  triples lie in the closed cube \([-m,m]^3\). The set cardinality and
  the filtered finite cardinality agree, including signs and zeros.
* For odd inputs the two forms coincide directly. For even inputs,
  dividing the entire equation by two replaces the coefficients
  \((8,2,64)\) and \((8,2,16)\) by \((4,1,32)\) and \((4,1,8)\).
  The cube bound uses \(m=n/2\). The site writes the same count equality
  in the reverse order.
* Every squarefree natural number is positive, which also gives the
  reverse implication from the site statement to the four theorems.

## Verification

The Lean 4.33.1 comparison passed in 4.58 seconds at 6,606,184 KiB.
All five axiom lists contain only `propext`, `Classical.choice` and
`Quot.sound`. The unresolved declaration in the imported problem
supplies only its type. I did not rebuild the external Lean 4.34.1
development. I compared the published definitions and all four signatures
with its [axiom and checker logs](https://github.com/Tariolle/tunnell-criterion/tree/6d9ff18180fe3e138e84ece8743b2bdb40012d65/verification).
The logs record 499,622 declarations accepted by con-leche and 522,413
by nanoda. The only differing shared name was the temporary weak BSD
assumption, which the merge replaced with the proved theorem. The
[MIT check](https://math.mit.edu/~drew/openai-bsd/) covers the BSD dependency.

[check.py](check.py) also compares a signed enumeration with a separate
integer-square-root count over nonnegative coordinates, weighting each
nonzero coordinate by two. All 6,148 comparisons passed for original
right sides up to 2,048, including zero and nonsquarefree inputs.

Run the arithmetic check with `python3 check.py`. For source checks, give
the script a directory with the following files using the hashes it lists.

* `live.lean` is the corrected upstream file.
* `tc/` contains the December 23 revision above.
* `mit` is the saved MIT verification page.

To repeat the Lean check from the repository root, set `UPSTREAM` to
the pinned upstream checkout with the site's Lean 4.33.1 and Mathlib
available. Use a fresh directory for the imported module.

```bash
set -eu
top=$PWD
work=$(mktemp -d)
mkdir "$work/OMAStatements"
m=OMAStatements/S_oeis_a006991_c2
cp "$UPSTREAM/statements/oeis-a006991-c2.lean" "$work/$m.lean"
cd "$work"
test "$(git hash-object "$m.lean")" = f7a02b9f760bf8103058281ae1ab07adbbb44ff9
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0
"$top/scripts/capped.sh" timeout 1800 lean -o "$m.olean" "$m.lean"
"$top/scripts/capped.sh" timeout 1800 lean "$top/problems/a006991-c2/Comparison.lean"
```
