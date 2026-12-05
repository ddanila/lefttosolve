# MO 323927 — Adjoint trace in the enveloping algebra

The [statement](https://mathoverflow.net/questions/323927/trace-of-the-adjoint-action-is-an-eigenvalue-in-mathrmul) asks whether the adjoint trace always occurs as an eigencharacter for the adjoint action on the enveloping algebra. Upstream `fc73e42dabf8cba661cbd40a28b141e14c078953` has statement blob `33a117a244d2d87898fdd3e6be9caa02dc21c94f`. On 5 December the root proof path returned 404 and the site reported no pending receipt. Both rival PRs were open. The live proof blobs `182edba8ed326c4533d4cb96f00d2c628a5cc0e4` in [#175633](https://github.com/lefttosolve2/open-math-agents/pull/175633) and `7b684e68661a70f68985f79a88fc55299e84be54` in [#175783](https://github.com/lefttosolve2/open-math-agents/pull/175783) count 17,390 and 22,836 characters, respectively. A replacement route needs at most 16,520 against that shorter file. Refresh the upstream proof and rival bytes before filing.

## Verified operator model

[Operators.lean](Operators.lean) uses weights 1, 20, 21, 22, 23 on the five generators other than `h`, so the trace on `h` is 87. The last four generators multiply by their own variables. The actions of `x` and `h` are the shift and Euler derivations plus multiplication by two extra variables. Lean checks the Lie homomorphism, the linear independence of the ordinary ordered words by evaluation at 1, and the formulas for testing powers of `h` on the last variable and powers of `x` on the preceding variable.

Recheck from the repository root with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. On the current host the cached checker workspace has both.

```sh
root=$PWD
export PATH="$HOME/.cache/lefttosolve-lean/lean-4.33.1-linux/bin:$PATH"
cd "$root/.git/goal-screen-new/mo-481653-fc"
"$root/scripts/capped.sh" lake env lean -DautoImplicit=false -j 2 "$root/problems/mo-323927/Operators.lean"
```

## Next proof step

The spanning proof adapts the left-multiplication closure argument in #175633 to ordinary powers. It adjoins `x` over the commuting four-generator subalgebra and then adjoins `h`. Lean checks that the resulting ordered words span and that evaluation at 1 is injective.

For an adjoint-trace eigenvector, transport its commutation with the last generator through evaluation at 1. On an ordered word the two sides differ by translation of the h-variable by 23, using `h_on_last` and the fact that `x` annihilates both that variable and the last of the four commuting variables. Extend to the whole algebra by `ordered_spans`. The polynomial identity `P(H + 23) = P(H)` forces the `H` degree to be zero by the leading coefficient of the difference. The preceding-variable test then yields `∂P/∂X = 0`, forcing the `X` degree to be zero in characteristic zero. The remaining weight-87 coefficient system on the four commuting generators has basis `bc³, b²cd, ac²d, abd²`. Into `c⁴, bc²d, b²d², acd²`, the shift matrix has rows `(1,0,0,0), (3,2,1,0), (0,1,0,1), (0,0,2,1)` and determinant −5.

The model and spanning file counts 12,159 characters using `tools/prooflen.py`. That leaves 4,361 characters at the last verified rival cutoff. The final statement-level check and proof length are still open.
