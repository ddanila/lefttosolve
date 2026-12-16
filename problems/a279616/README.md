# A279616

[OEIS](https://oeis.org/A279616) requires nonnegative coordinates. [Sun’s signed representation](https://arxiv.org/abs/1701.05868) leaves a sign condition open.

[Reduction R2](../../reductions/oeis-a279616.R2.lean) removes factors of 16 by scaling all coordinates by 4. For n = 16^k + g²m with m positive and r² ≡ −2 modulo m, [H1](../../proofs/oeis-a279616.R2.H1.lean) gives m = a² + 2b². Take x = 4^k, y = z = g|b| and w = g|a|. Both files passed the local upstream checker. File H1 after [PR #303157](https://github.com/lefttosolve2/open-math-agents/pull/303157) lands and the dependency and competition checks pass.

For the remaining inputs H2 needs a point on s² + u² + v² + 9w² = 9n with s = 4^k and u,v congruent to −1 modulo 3. The sector lemma proves that the inverse coordinates (s+2u+2v, 2s+u−2v, −2s+2u−v) are divisible by 9. The open step is to find such a point with all three numerators nonnegative simultaneously.
