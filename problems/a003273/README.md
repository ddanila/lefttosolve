# A003273, sufficiency of Tunnell’s counts

[The Lean question](https://github.com/lefttosolve2/open-math-agents/blob/2ced7715a5816420beed2ebb2d6e529e04bd0eb7/statements/oeis-a003273.lean#L29-L50) asks for the converse on positive squarefree integers. The [OEIS entry](https://oeis.org/A003273) mentions a ratio. The formal equation makes sense even when both counts vanish, as they do at 5 and 6. The separate asymptotic question in the brief is outside this theorem.

[Tariolle's unconditional converses](https://github.com/Tariolle/tunnell-criterion/blob/6d9ff18180fe3e138e84ece8743b2bdb40012d65/TunnellPort/Unconditional.lean#L31-L37) from December 23 suffice. See the [A006991 checks](../a006991-c2/README.md) for the five shared definitions, published checker logs and weak BSD dependency, including the attribution to Richard Morley-Smith with TauCeti and OpenAI. The two older reports for R1.H1 and R1.H2 cite Tunnell’s original paper on individual steps. The unconditional converse is the question at the root.

## Comparison

[Implication.lean](Implication.lean) proves equivalence to the two converse statements together, leaving both as explicit propositions. It needs no necessity theorem.

* The site counts triples of natural numbers in the range from 0 through `2n` after subtracting `n` in each coordinate. This shift is injective. For positive coefficients every signed solution has each coordinate square at most `n`, so adding `n` gives a valid index in each coordinate. This proves surjectivity, including at the endpoints and zero.
* For odd inputs the two forms have coefficients `(2,1,8)` and `(2,1,32)`. For even inputs they have `(8,2,16)` and `(8,2,64)`. These already match the integer equations in the external theorem. Reversing the equality puts the factor of two on the same side.
* The site explicitly requires positive legs. A positive area makes their product positive. Taking absolute values preserves the area and the sum of squares. A leg cannot vanish, so the hypotenuse cannot vanish either. This also supplies a positive hypotenuse for the informal question.

Lean 4.33.1 checked the five printed theorems with only the three standard axioms in 4.35 seconds at 6,597,428 KiB peak RSS. The comparison uses site statements only for their definitions and types. I checked the author’s published records without rebuilding the external BSD proof.

## Independent calculation

[check.py](check.py) compares 100 full shifted cubes with direct signed counts. The latter enumerate signed triples for all right sides through 10,000. Testing the squarefree parts reproduces [all 5,742 indexed OEIS values](https://oeis.org/A003273/b003273.txt), of which 3,503 are squarefree. Removing a square factor corresponds to dividing all three rational sides by the square root of that factor. The table has SHA-256 `5f1003770910ff16485f973d6a33f0dda5685ca635893cca36d26ac95ea003df`.

Run `python3 problems/a003273/check.py` from the repository root for the arithmetic. Supply the downloaded table as the first argument and the [A006991 source directory](../a006991-c2/README.md) as the second for the extra checks. For Lean, run the A006991 reproduction first and continue in that temporary directory with `UPSTREAM` pointing to the site revision linked above.

```bash
mkdir -p Comparisons
cp "$top/problems/a006991-c2/Comparison.lean" Comparisons/Tunnell.lean
cp "$UPSTREAM/statements/oeis-a003273.lean" OMAStatements/S_oeis_a003273.lean
test "$(git hash-object OMAStatements/S_oeis_a003273.lean)" = 1e88156b3f80215253a6fd71da57f40adc0dcb88
for m in Comparisons/Tunnell OMAStatements/S_oeis_a003273
do
  "$top/scripts/capped.sh" timeout 1800 lean -o "$m.olean" "$m.lean"
done
"$top/scripts/capped.sh" timeout 1800 lean "$top/problems/a003273/Implication.lean"
```

On December 31 at 01:31 UTC no opposing root was present among eight related PRs or 11,519 queued batches. A related batch touched only the already merged first step. The desk’s public solved count was still dated December 30 at 22:05 UTC. Recheck after refresh before filing a publication report. No award is claimed.
