# Which factorials are products of smaller factorials?

The [A034878 theorem](https://lefttosolve.com/p/oeis-a034878) allows
repetitions. [The OEIS conjecture](https://github.com/oeis/oeisdata/blob/dd7c14a1e21389ed337666e390d3288dfe58134a/seq/A034/A034878.seq#L5-L10)
holds with exactly the proposed exceptions. Assuming
[Rahil Banthia's classification](https://github.com/anotb/power-factorials/blob/0c18f3fc71e73e2b027c76bc0ba819a902fa8b38/Solution.lean#L34-L43),
[Implication.lean](Implication.lean) proves

$$
A034878 = (A001013 \setminus \{2\}) \cup \{9,10\}.
$$

## Derivation

If $n!$ factors into smaller factorials, a factor $(n-1)!$ gives the
result by cancellation. Otherwise remove all $0!$ and $1!$ factors.
For $n\ge2$ the remaining indices lie between 2 and $n-2$. Sorting
them now gives exactly the input of `Erdos373.mem_S_iff`. The two
identities at 10 and the one at 9 give exceptions. The identity at 16
is harmless because $16=(2!)^4$.

Conversely, take a product of factorials equal to $n\ne2$, with $n>0$.
Discard the unit factors. For every remaining index $a$, we have
$a!\mid n$, so $a<n$. Adjoin $(n-1)!$ as in Murthy's construction.
Repetitions are permitted. At 1, the empty product works for both lists.

All three discrepancies are proved separately without any classification
hypothesis. We have $2=2!$ while $2!$ has no factorization using only
indices below 2. And $9!=7!\,3!\,3!\,2!$ and $10!=7!\,6!$.
In a product of factorials, every prime divisor $p$ forces $p!$ to
divide the product. This excludes 9 using 3 and excludes 10 using 5.

## Checks

The [A075082 comparison](../a075082-c2/README.md) verifies the external
statement against [Palomar's kernel records](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50689918892).
Both comparisons keep that classification explicit. This
comparison uses only the type of the imported site theorem. Lean 4.33.1
checked all nine declarations in 4.11 seconds, peak RSS 6,587,936 KiB.
All use only standard axioms.

[check.py](check.py) regenerated all 10,000 tabulated products in
[A001013](https://oeis.org/A001013/b001013.txt) through
134,659,388,076,982,272,000. Applying the three exceptions gives all
223 rows of [A034878](https://oeis.org/A034878/b034878.txt) through
4,976,640. The last row has no final newline. An independent search by
division gives just the four known identities for indices up to 256
with a gap of at least two. At each step the largest remaining prime
must occur in the next factorial. The code checks the valuation bound
for every possible next factor before using it.

Earlier [receipt 140102](https://lefttosolve.com/r/140102) covers a
separate finite step. The published classification explains the root
without using that step.

## Recheck

First run the [A075082 instructions](../a075082-c2/README.md) in Bash.
Continue in the same shell in the temporary directory with the matching
Lean and Mathlib environment.

```bash
set -euo pipefail
cd "$work"
mkdir a075082-c2
cp "$top/problems/a075082-c2/Implication.lean" a075082-c2/
"$top/scripts/capped.sh" timeout 1800 lean -o a075082-c2/Implication.olean a075082-c2/Implication.lean
w="$top/problems/a034878"
for n in 034878 001013
do
  curl -fsSL "https://oeis.org/A$n/b$n.txt" -o "b$n.txt"
done
"$top/scripts/capped.sh" timeout 1800 python3 -I "$w/check.py" .
rev=8892b855eeffcf0cb13049e9fe08a43edf3e7305
m=OMAStatements/S_oeis_a034878
curl -fsSL "$raw/lefttosolve2/open-math-agents/$rev/statements/oeis-a034878.lean" -o "$m.lean"
test "$(git hash-object "$m.lean")" = acdc7167bc06aa1c96a5241f204e2ef4da29d7ed
"$top/scripts/capped.sh" timeout 1800 lean -o "$m.olean" "$m.lean"
"$top/scripts/capped.sh" timeout 1800 lean "$w/Implication.lean"
```
