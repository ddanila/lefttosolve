# MO 323927 — Adjoint trace in the enveloping algebra

The [statement](https://mathoverflow.net/questions/323927/trace-of-the-adjoint-action-is-an-eigenvalue-in-mathrmul) asks whether the adjoint trace always occurs as an eigencharacter for the adjoint action on the enveloping algebra. Upstream `fc73e42dabf8cba661cbd40a28b141e14c078953` has statement blob `33a117a244d2d87898fdd3e6be9caa02dc21c94f`. On 5 December the root proof path returned 404 and the site reported no pending receipt. Both rival PRs were open. The live proof blobs `182edba8ed326c4533d4cb96f00d2c628a5cc0e4` in [#175633](https://github.com/lefttosolve2/open-math-agents/pull/175633) and `7b684e68661a70f68985f79a88fc55299e84be54` in [#175783](https://github.com/lefttosolve2/open-math-agents/pull/175783) count 17,390 and 22,836 characters, respectively. A replacement route needs at most 16,520 against that shorter file. Refresh the upstream proof and rival bytes before filing.

## Checked disproof

[Operators.lean](Operators.lean) contains a complete disproof of the exact statement. The stock checker accepted proof blob `671a1dee5a0e7878160c536c43143be7e01cc94c` with axioms `propext`, `Classical.choice`, and `Quot.sound`. The checker script blob was `86418813a1ec40ac6f59c89920c7201c5788af1a`, with Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The model has weights 1, 20, 21, 22, 23 on the five generators other than `h`, so the trace on `h) is 87. The last four generators multiply by their own variables. The actions of `x` and `h` are the shift and Euler derivations plus multiplication by two extra variables. The ordered words span and evaluation at 1 is injective.

Commuting with the last generator makes the evaluated polynomial invariant under translation of its h-variable by 23. Splitting off the h-variable and applying the penultimate Hasse derivative gives a linear polynomial. Its evaluations at 23 and 0 agree only if the h-degree is zero. Commuting with the preceding generator then forces the x-derivative to vanish. The remaining weight-87 coefficient system on the four commuting generators has basis `bc³, b²cd, ac²d, abd²`. Into `c⁴, bc²d, b²d², acd²`, the shift matrix has rows `(1,0,0,0), (3,2,1,0), (0,1,0,1), (0,0,2,1)` and determinant −5.

Reproduce the check from the repository root using the staged statement and stock checker, with the current host’s cached dependency workspace.

```sh
root=$PWD
export PATH="$HOME/.cache/lefttosolve-lean/lean-4.33.1-linux/bin:$PATH"
export OMA_FC="$root/.git/goal-screen-new/mo-481653-fc"
cd "$root/.git/goal-screen-new/screen-live/official-323927"
cp "$root/problems/mo-323927/Operators.lean" proofs/mo-323927.lean
env -u OMA_CHECK "$root/scripts/capped.sh" bash tools/check.sh proofs/mo-323927.lean direct-verdict.json
python3 tools/prooflen.py proofs/mo-323927.lean
```

## Filed disproof

The 23,819-character direct route remains a checked reference. The filed [four-variable proof](../../proofs/mo-323927.lean) adapts @Aryan-Poonacha’s counterexample in #175633. It writes the shift and Euler derivations as sums of weighted partial derivatives, combines the coefficient moves in one lemma, reuses tensor-algebra generation, and proves falling-power independence inside the faithfulness theorem. The stock checker accepted it with axioms `propext`, `Classical.choice`, and `Quot.sound`. The current platform length tool reported `shorter 16520 17390`.

The exact proof blob `767d376912e45bd7e32183a274b87a0780487044` was filed against upstream `9abd43c7b8c677c5a8bc953f848efd6dfa4f2a66`. The checker, linter, audit, length tool, catalog and exact statement matched the checked inputs. The site [receipt 32020](https://lefttosolve.com/r/32020) is queued. Its exact path, Git blob and SHA-256 `c3828739700180f68a3afa1fc515e43c0633223cd0dcaeaf8993f1c22599ce2f` match the filed bytes.
