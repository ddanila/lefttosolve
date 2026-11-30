# A273611 Rule 809 at dyadic sampling times

The theorem counts the ON cells after (2^n-1) steps for
(nge 5). The proof verifies a packed binary automaton on time
and absolute cell coordinates. Compatibility along adjacent
faces connects its state labels to the four neighbors used in
the Rule 809 update. The population at dyadic sampling times
then follows from four subdivision coefficients with multipliers
4, 3, 2, and 1.

[Proof PR #46825](https://github.com/lefttosolve2/open-math-agents/pull/46825)
merged at 00:52:56 UTC on 2026-11-29. The local
[proof](../../proofs/oeis-a273611.lean) matches the file in the
merge commit and on upstream main when archived.

- Merge commit `a121135fd27f79b362e85c2c74ad752ecfb6ec8f`
- Proof SHA-256 `f8749ef68e082e57ac55f6d2fe73e8a9528b1cc4e41601176ee3f4cc80ef0161`
