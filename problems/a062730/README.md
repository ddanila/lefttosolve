# A062730 and equal gaps in Pascal’s triangle

The equal-gap hypothesis [R3.H1](https://lefttosolve.com/p/oeis-a062730.R3.H1)
follows from [R2.H1](https://lefttosolve.com/p/oeis-a062730.R2.H1). It does
not need the extra curvature, divisibility or prime exclusions in R3.
This leaves the unequal-gap cases R3.H2 and R3.H3 open.

On December 28 @PythonProgrammer77 published
[an exclusion for equally spaced terms](https://gist.github.com/PythonProgrammer77/71133ff2f89aaaed14abcd158f77654c/1a4599fa6d014bdad19caaacdd22e709053d7790#file-readme-md).
It rules out a progression centered at column `j` in row `r` with common
index gap `d ≥ 4`, `d ≤ j` and `2(j+d) ≤ r`. The paper credits
@yuka30240 for the centered expansion, least common multiple comparison,
prime gap and monotonicity arguments. The R2 reduction is by @UlteriorAI.
The R3 reduction is by @yuka30240.

## Two checks

[Implication.lean](Implication.lean) checks the published conclusion against
R2.H1. Center the progression at `i+d`. The equality in the hypothesis
contradicts the exclusion, so the implication to the square alternatives
is vacuous. Separately, if `i < j < k` and `j-i = k-j`, then with
`d = k-j` we have `i+d = j` and `i+2d = k`. The strict inequality
`d(r-j-k) < k` and the binomial equation are exactly the two R2 premises
after this substitution. This is the proof of `PascalGap.transfer`.

The paper’s three programs ran unchanged in a temporary sandbox with
network access disabled, Python 3.14.4, SymPy 1.14.0 and G++ 15.2.0 in C++17 mode at `-O3`.
The exact interpolation and rational error bounds passed. The large-row
program inspected 204,299,370 pairs and 100,146 square tests with no hits.
The small-row program reduced the possible upper bound on the gap to
281, 179 and then 153. It searched 270,975 intervals with 5,537,497 exact
sign comparisons and found no roots. Reproducing the programs alone
leaves the paper’s mathematical estimates to check.

[Compose.lean](Compose.lean) uses the merged Lean route instead. In
[the reduction](https://github.com/lefttosolve2/open-math-agents/blob/7b9ba4779be0aa3b3f6973774eaacc742f3f4f23/reductions/oeis-a062730.R2.H1.R2.lean)
@PythonProgrammer77 separated the argument into four parts.

| Part | Upstream proof | Method |
| --- | --- | --- |
| H1 | [#393720](https://github.com/lefttosolve2/open-math-agents/pull/393720) | An elementary bound on the least common multiple |
| H2 | [#393648](https://github.com/lefttosolve2/open-math-agents/pull/393648) | A rational expansion and inverse error bound |
| H3 | [#393358](https://github.com/lefttosolve2/open-math-agents/pull/393358) | Short-interval divisibility and exact residual checks |
| H4 | [#393296](https://github.com/lefttosolve2/open-math-agents/pull/393296) | Residue classes for the last quartic test |

H3 also credits @yuka30240 and @UlteriorAI. For each of these proofs
[stage.py](stage.py) changes only the exported theorem name so that
the four modules can be imported together. The original source hashes
are checked before staging. The statement and all three reductions
are copied unchanged. The resulting `PascalGap.composed` proves R3.H1 without
any external premise. Lean reports only `propext`, `Classical.choice`
and `Quot.sound`. This is a local replay for attribution and review.
It is not a new proof submission or a solution to all of A062730.

| Module | Wall time in seconds | Peak RSS in KiB |
| --- | ---: | ---: |
| Statement | 4.35 | 6,578,192 |
| R2 | 24.72 | 7,259,320 |
| R3 | 27.87 | 7,508,360 |
| R2.H1.R2 | 7.40 | 6,713,928 |
| Implication | 4.25 | 6,596,308 |
| Part 1 | 31.54 | 6,887,108 |
| Part 2 | 60.24 | 7,934,656 |
| Part 3 | 58.33 | 9,685,616 |
| Part 4 | 107.96 | 8,044,792 |
| Composition | 4.28 | 6,604,352 |

The four unchanged inputs used the 16 GiB limit for merged dependencies.
The remaining runs used a 7 GiB cgroup memory limit. Process RSS
includes shared mappings, so it can exceed the memory charged to the
cgroup. All checks ran one at a time with a 30-minute timeout.

## Reproduce the Lean check

Use the [pinned upstream tree](https://github.com/lefttosolve2/open-math-agents/tree/7b9ba4779be0aa3b3f6973774eaacc742f3f4f23)
as `UPSTREAM`, Lean 4.33.1 on `PATH` and that project’s mathlib
dependencies on `LEAN_PATH`. From this repository run

```sh
set -eu
top=$PWD
work=$(mktemp -d)
python3 problems/a062730/stage.py "$UPSTREAM" "$work/replay"
cd "$work/replay"
export LEAN_PATH="$PWD:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0 LEAN_NUM_THREADS=2
for i in OMAStatements/S_oeis_a062730 OMAReductions/R_oeis_a062730_R2 \
         OMAReductions/R_oeis_a062730_R3 OMAReductions/R_oeis_a062730_R2_H1_R2
do
    CAP_GB=16 "$top/scripts/capped.sh" timeout 1800 lean -o "$i.olean" "$i.lean"
done
export LEAN_NUM_THREADS=3
for i in Implication Part1 Part2 Part3 Part4 Compose
do
    CAP_GB=7 "$top/scripts/capped.sh" timeout 1800 lean -o "$i.olean" "$i.lean"
done
```

All eight original files matched their recorded Git hashes after reversing
the four name changes. Changing any one input or specifying an occupied
destination made staging fail. The upstream statement includes the usual
placeholder for the conjecture. The final axiom list excludes `sorryAx`.
