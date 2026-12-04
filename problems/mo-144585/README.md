# MO 144585

The merged goal asserts integrability and zero expectation at random time `W_t²`. The original answer supplies the sign symmetry argument. The exact proof path was absent on local upstream main, the all-state PR searches for the title and path found no competing proof, and the settled records had no matching entry. The public problem page still showed stale statement data. [Merged statement](https://github.com/lefttosolve2/open-math-agents/pull/146010) · [Original answer](https://mathoverflow.net/a/144595)

For `t > 0`, put `X = W_t`. At deterministic time `s`, write `W_s = (min(s,t)/t) X + R_s`, where `R_s` is a centered Gaussian independent of `X` and has variance `s - min(s,t)²/t`. If `S` is a capped dyadic floor of `X²`, summing over its finitely many level sets gives `E[W_S²] ≤ 2 E[X²] = 2t`. The pinned Mathlib provides joint Gaussian evaluation, independence from zero covariance, and Fatou's lemma. Fatou and path continuity give integrability at the limit. At each finite grid, sign symmetry makes the integral of each bounded odd clip zero. Bounded convergence passes this to the random-time evaluation, and integrability then removes the clip. At `t = 0`, use `W_0 = 0` almost surely.

A seeded numerical check took 200,000 Gaussian conditional draws at each of `t = 1/4, 1, 4`. Estimated means were 0.00106, −0.00043 and 0.00630, each within two estimated standard errors of zero.

The full argument is in [the submission file](../../proofs/mo-144585.lean). The finite-level proof uses the bound `4t`, which suffices for Fatou. The zero expectation follows by applying sign symmetry to bounded odd clips and using dominated convergence twice.

The official checker accepted Git blob `9398a5f0acca048f80e31ccaa27e32fa5b44d082` at 06:25 UTC on 2026-12-04 against statement SHA-256 `a54a1e2ccfa2f32a097400ba824d909e018acd80bfc0ce46581017279b5ef386`, using only `propext`, `Classical.choice`, and `Quot.sound`.
