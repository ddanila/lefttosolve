# Jordan–Pólya numbers and smaller factorials

[The A001013 question](https://lefttosolve.com/p/oeis-a001013)
and [A034878](../a034878/README.md) are equivalent. The proof of
equivalence in [Implication.lean](Implication.lean) is unconditional.
It uses only the types of the two imported site theorems.

* A001013 uses multisets of indices at least 2. A034878 uses lists
  and permits 0 and 1. Erase every 0 and 1. The product stays the same,
  and any strict upper bound on the indices is preserved. Conversely,
  enumerate any multiset as a list, preserving multiplicities.
* A001013 leaves out 2, 9 and 10. The missing cases needed in A034878
  follow from the elementary verification in `A034878.boundary`.
  At 1, the empty product works in both directions.

The [OEIS entry](https://github.com/oeis/oeisdata/blob/dd7c14a1e21389ed337666e390d3288dfe58134a/seq/A001/A001013.seq#L5-L8)
and the [other entry](https://github.com/oeis/oeisdata/blob/dd7c14a1e21389ed337666e390d3288dfe58134a/seq/A034/A034878.seq#L5-L8)
give the same exception set. The site's
[December 31 list of paired questions](https://github.com/lefttosolve2/open-math-agents/blob/0f42df45237a34e1543c9e2fb5a72aa0e1e9f3a7/data/twins.json)
had no pair for these IDs. They express one mathematical fact.

Only the final application uses
[Banthia's classification](https://github.com/anotb/power-factorials/blob/0c18f3fc71e73e2b027c76bc0ba819a902fa8b38/Solution.lean#L34-L43) as an input.
The [recorded kernel verification](../a075082-c2/README.md) and
[tabulated values](../a034878/check.py) were checked separately.
Lean 4.33.1 elaborated the four declarations in 4.17 seconds,
peak RSS 6,576,680 KiB, with only the three standard axioms.

## Recheck

After the [A034878 checks](../a034878/README.md) continue in the same shell.

```bash
set -euo pipefail
cd "$work"
mkdir a034878
cp "$top/problems/a034878/Implication.lean" a034878/
"$top/scripts/capped.sh" timeout 1800 lean -o a034878/Implication.olean a034878/Implication.lean
w="$top/problems/a001013"
rev=0f42df45237a34e1543c9e2fb5a72aa0e1e9f3a7
m=OMAStatements/S_oeis_a001013
curl -fsSL "$raw/lefttosolve2/open-math-agents/$rev/statements/oeis-a001013.lean" -o "$m.lean"
test "$(git hash-object "$m.lean")" = 7758d2bc1d51bb87331075175d0c49ba01d294ca
"$top/scripts/capped.sh" timeout 1800 lean -o "$m.olean" "$m.lean"
"$top/scripts/capped.sh" timeout 1800 lean "$w/Implication.lean"
```
