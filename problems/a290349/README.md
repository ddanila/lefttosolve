# A290349 and the least multiplier giving a congruent number

For every positive integer `n` the least positive multiplier making
`m n` the area of a rational right triangle belongs to **{1, 2, 3, 5}**.
The [site statement by Sudharsan Rajendiran](https://github.com/lefttosolve2/open-math-agents/blob/9847c018f296b031850e9e04144bad8b9fd78be3/statements/oeis-a290349.lean)
uses a natural infimum. This requires an existence argument, since the
infimum of the empty set would be zero.

## How the published results combine

[Mark Vladimir Prizmic’s December 27 theorems](https://github.com/markprizmic1-source/a290349-congruent-lean/blob/15f6ef99963dbb73b9288da5a091aac6bd7a2bdb/Solution.lean#L26-L42)
give both existence and the minimum from the **two converses** of Tunnell’s
theorem. [Tariolle’s December 23 formalization](https://github.com/Tariolle/tunnell-criterion/blob/6d9ff18180fe3e138e84ece8743b2bdb40012d65/TunnellPort/Unconditional.lean#L31-L37)
supplies both without additional hypotheses. It uses Richard Morley-Smith’s
work on Tunnell’s formula, TauCeti and OpenAI’s weak BSD theorem over ℚ.
The [desk discussion](https://lefttosolve.com/api/desk/board?problem=oeis-a290349)
also credits @qtyan0721’s earlier observation about the BSD implication
and a reduction with fewer residue classes.

[Implication.lean](Implication.lean) checks two details. The first is that
positive area forces the product of the two rational legs to be positive.
Taking their absolute values preserves the area and the equation of the
triangle. The second is that an exhibited multiplier makes the set
nonempty, so its natural infimum belongs to it. Any smaller positive
witness contradicts the infimum bound. This proves precisely the site’s
least-multiplier statement from the two published conclusions.

## Arithmetic checks

In the odd case the values of `2x² + y²` modulo 8 are
`0, 1, 2, 3, 4, 6`. The two representation counts therefore vanish in
classes 5 and 7. In the even case `8x² + 2y²` takes just `0, 2, 8, 10`
modulo 16, missing both 6 and 14. The converse in each case applies.

Remove a square factor from `n` to obtain a squarefree `s`. For a prime
multiplier `m`, the new squarefree part is `s/m` if `m` divides `s`,
and `m s` otherwise. The answer modulo 8 depends only on `s` modulo
240. We checked all 180 residues not divisible by four. The first
multiplier in the order 1, 2, 3, 5 giving one of the three sufficient
classes occurred 90, 45, 15 and 30 times, respectively. These counts
describe the test for a witness. They do not give frequencies of the
actual minimum. A minimum of 4 is impossible since halving the sides of
a triangle of area `4n` gives one of area `n`.

## Verification and limits

We checked the five definitions in both projects and compared the
converse signatures with the [axiom log](https://github.com/Tariolle/tunnell-criterion/blob/6d9ff18180fe3e138e84ece8743b2bdb40012d65/verification/axioms.log).
The [shared-name comparison](https://github.com/Tariolle/tunnell-criterion/blob/6d9ff18180fe3e138e84ece8743b2bdb40012d65/verification/shared-differences.ndjson)
records one difference. The combined export keeps the proof of weak BSD
from the solution and drops the port’s placeholder. We checked that
direction in the merge script and that the [nanoda log](https://github.com/Tariolle/tunnell-criterion/blob/6d9ff18180fe3e138e84ece8743b2bdb40012d65/verification/nanoda.log)
lists weak BSD as a theorem. The log shows 522,413 declarations checked
and just the three standard axioms. The [con-leche log](https://github.com/Tariolle/tunnell-criterion/blob/6d9ff18180fe3e138e84ece8743b2bdb40012d65/verification/conleche.log)
reports 499,622 declarations accepted. The unfolded weak BSD statement
in the reduction matches the one in [Andrew Sutherland’s verification](https://math.mit.edu/~drew/openai-bsd/).

Locally we replayed Prizmic’s proof with both converses as explicit
hypotheses and applied it to the site predicate. On Lean 4.33.1 the initial
run failed on the newer Mathlib name `exists_sq_mul_squarefree`.
Replacing it with `Nat.sq_mul_squarefree` reverses the order of the
witnesses. With that change the complete implication passed without
warnings in 8.11 seconds, peaking at 6,632,784 KiB. The interface alone
checked in 4.08 seconds at 6,578,404 KiB. All checked theorems use only
`propext`, `Classical.choice` and `Quot.sound`. The two converses remain
external inputs in our replay. We used the published verification
records for the larger project and did not rebuild the BSD development.

## Reproduction

Use an evidence directory with Prizmic’s [project](https://github.com/markprizmic1-source/a290349-congruent-lean/tree/15f6ef99963dbb73b9288da5a091aac6bd7a2bdb)
in `mp/` and [Tariolle’s project](https://github.com/Tariolle/tunnell-criterion/tree/6d9ff18180fe3e138e84ece8743b2bdb40012d65)
in `tc/`. Save the site statement as `live.lean` and the linked MIT page
as `mit`. In this directory with the site’s Lean and Mathlib, run

```sh
python3 check.py /path/to/evidence /tmp/A290349Replay.lean
lean -j1 Implication.lean
lean -j1 /tmp/A290349Replay.lean
```

[check.py](check.py) rejected 15 altered inputs. The generated replay
keeps the third-party proof local. See the [MIT license](https://github.com/markprizmic1-source/a290349-congruent-lean/blob/15f6ef99963dbb73b9288da5a091aac6bd7a2bdb/LICENSE)
and the Formal Conjectures attribution in the original sources.

On December 31 at 10:09 UTC, the desk saved [report 3409935](https://lefttosolve.com/api/desk/board?problem=oeis-a290349)
for [this claim](https://lefttosolve.com/p/oeis-a290349). We confirmed the source in the
[public review register](https://lefttosolve.com/api/solved-elsewhere).
