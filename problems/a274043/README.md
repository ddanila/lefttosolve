# A274043 and the congruent number theorem

[The site](https://github.com/lefttosolve2/open-math-agents/blob/38b2815f9357e635462ad475d6bc780b128907e4/statements/oeis-a274043.lean) asks whether every squarefree natural number congruent to 5, 6 or 7 modulo 8 is a primitive congruent number. Here primitive means exactly squarefree. The triangle must have **positive rational** sides and area `n`.

## Two arguments

1. [Mingze Gao, Theorem 1.1](https://hexagonmath.org/pdf/2612.04858v1#page=1), published December 20, gives the triangle even without squarefreeness. See [§8.3 and Appendix A](https://hexagonmath.org/pdf/2612.04858v1#page=17) and the [formal residue result](https://github.com/JonahGao786/effective-bsd/blob/46a284a75374cdfada7b9e8b0bf827ac27f28db6/verification/upstream/ResidueA1.lean). In [Implication.lean](Implication.lean), `gao` imports the exact [independent target](https://github.com/JonahGao786/effective-bsd/blob/06546d562cb0fd5cc20cd7479707479bfeebdf38/verification/a1/Target.lean) as a premise, keeps the sides and changes `a*b = 2*n` to `a*b/2 = n`. The original squarefree hypothesis supplies the other conjunct. The same proof covers [R1.H2](https://github.com/lefttosolve2/open-math-agents/blob/38b2815f9357e635462ad475d6bc780b128907e4/reductions/oeis-a274043.R1.lean). Thanks to [@MonMothma1ABY, note 3365681](https://lefttosolve.com/api/desk/board?problem=oeis-a274043.R1.H2) for the pointer.
2. [Tariolle’s four Tunnell implications](https://github.com/Tariolle/tunnell-criterion/blob/6d9ff18180fe3e138e84ece8743b2bdb40012d65/TunnellPort/Unconditional.lean#L23-L37) also suffice via the [A006991 comparison](../a006991-c2/README.md). For odd `n`, neither form `2x²+y²+cz²`, with `c = 8, 32`, can be 5 or 7 modulo 8. For even `n`, the target `n/2` is 3 modulo 4 while `4x²+y²+cz²` reduces to a square. Thus both counts in the applicable criterion vanish. Lean proves this unconditionally for the exact finite cubes, then `via_Tunnell` takes the external criterion as a premise. Compare [Mark Vladimir Prizmic’s modular argument](https://github.com/markprizmic1-source/a290349-congruent-lean/blob/15f6ef99963dbb73b9288da5a091aac6bd7a2bdb/Solution.lean), which uses modulus 16 for the even case.

## Checks on December 31

I compared the 53 files under [verification/a1](https://github.com/JonahGao786/effective-bsd/tree/06546d562cb0fd5cc20cd7479707479bfeebdf38/verification/a1) and the source of the theorem with the pinned tree. The [release](https://github.com/JonahGao786/effective-bsd/releases/tag/v0.5.1) metadata agrees with both published archive sizes and hashes. Gao credits GPT-6.3 Astra in Codex for formalization. The published material records the dependency on the BSD rank lower bound, three standard Lean axioms, 451,394 declarations and two checks against 1,932 Init declarations. Grouping constructors and recursors gives 438,803 additions for Lean4Lean and con-leche. Nanoda counts 460,736 with 9,342 extra recursors. The stock Lean replay used two unfolding hint changes.

I reran the author's **record** checker offline. It matched both statement checks, five interchange records, 14 proof parts, 19 selected proof edges and 438,803 additions. I did not rebuild the Windows archive or repeat the large external kernel runs. [check.py](check.py) independently checks the source mapping, records, hashes, 1,152 modular cases and exact triangles for 5, 6 and 7. The local comparison compiled in Lean 4.33.1 in 5.27 seconds at 6,701,496 KiB peak RSS. All four printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The external mathematical hypotheses remain visible in the theorem types.

## Reproduction

Use the repository root, an absolute `UPSTREAM` directory at the linked site revision, an absolute `GAO` directory at the pinned verification revision, the site's Lean 4.33.1 environment with Mathlib on `LEAN_PATH`, and optionally `RELEASE` pointing to the GitHub release JSON for v0.5.1. Run external code in isolation.

```bash
set -eu
top=$PWD
python3 problems/a274043/check.py "$GAO" ${RELEASE:+"$RELEASE"}
(cd "$GAO/verification/a1" && python3 check_replay.py)
work=$(mktemp -d)
cd "$work"
mkdir OMAStatements OMAReductions Comparisons
cp "$UPSTREAM/statements/oeis-a274043.lean" OMAStatements/S_oeis_a274043.lean
cp "$UPSTREAM/statements/oeis-a006991-c2.lean" OMAStatements/S_oeis_a006991_c2.lean
cp "$UPSTREAM/reductions/oeis-a274043.R1.lean" OMAReductions/R_oeis_a274043_R1.lean
cp "$GAO/verification/a1/Target.lean" Comparisons/Target.lean
cp "$top/problems/a006991-c2/Comparison.lean" Comparisons/Tunnell.lean
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0
for m in OMAStatements/S_oeis_a274043 OMAStatements/S_oeis_a006991_c2 \
  OMAReductions/R_oeis_a274043_R1 Comparisons/Target Comparisons/Tunnell
do
  "$top/scripts/capped.sh" timeout 1800 lean -o "$m.olean" "$m.lean"
done
"$top/scripts/capped.sh" timeout 1800 lean "$top/problems/a274043/Implication.lean"
```

On December 31 at 10:10 UTC, the desk saved [report 3409958](https://lefttosolve.com/api/desk/board?problem=oeis-a274043)
for [this claim](https://lefttosolve.com/p/oeis-a274043). We confirmed the source in the
[public review register](https://lefttosolve.com/api/solved-elsewhere).
