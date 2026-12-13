# Initial returns for A345877

For [Alkan's conjecture](https://oeis.org/A345877) write d = i + 1 ≥ 2.
Start at x(1) = 1. Divide x(n) by d when possible, and otherwise
set x(n+1) = n+1 − x(n). Does every positive m occur infinitely often
for **each fixed d**? This remains open here.

## Proved in [Return.lean](Return.lean)

Two successive reflections increase the value by one. Credit to @hafidh561
on desk #865709 for this observation. From a pair x, y = n+1 − x, the
two interleaved progressions x+r and y+r run until one reaches a multiple
of d. The first such multiple determines both the next quotient and the
time at which it appears.

Put T(j) = 1 + j(2d−1). Then x(T(j)) = 1 whenever 3j ≤ d+4.
For 1 ≤ m ≤ j ≤ d in this range, x(T(j)+2(m−1)) = m.
In the induction step with j ≥ 1 and 3j ≤ d+1, the values at offsets
2j and 4j−2 are both 2j. From the latter position the progression
starting at 2j reaches d first, giving 1 at T(j+1).

The spacing changes predictably. For d ≥ 9 and j = floor((d+4)/3),
the middle progression reaches d early. The value at T(j+1)−1 is 1
and the value at T(j+1) is T(j+1)−1. These times describe selected
visits, without excluding intervening ones.

* **rectangle** gives k visits to each m from 1 through M when
  3(M+k−1) ≤ d+4, by index 2(M+k−1)d + M − k. Take j from m through m+k−1.
* **five_hits** and **sharp** give five visits to every m from 1 through 10
  by index 274d for every d ≥ 2. Lean checks explicit witnesses for
  d = 2 through 41 using kernel reduction. For d = 3 the only visits to
  10 before index 821 are 281, 296, 305 and 378, ruling out 273d.
* **diagonal** reduces the full question to finding one visit after h for
  every 1 ≤ m ≤ h and d ≥ 2 satisfying 2d ≤ h or d+4 < 3m. Otherwise
  j = m already works. The test has finitely many pairs for each h,
  but h is unbounded and the test supplies no upper bound on the search.

## Larger check using C++

Every m from 1 through 100 occurs at least 100 times by index 1,098,167d.
For d ≥ 597 the rectangle bound gives 398d. For d = 2 through 596,
[coverage.cpp](coverage.cpp) compares a direct recurrence and a jump
between division times. They agree on all 59,500 indices of the 100th
visit. The largest index is 96,381,347. The largest required integral
multiplier comes from d = 2, m = 97, with index 2,196,333.
The finite computation here is outside Lean.

## Reproduction

From the repository root, with Lean 4.33.1 and the matching Mathlib on
the search path and the upstream checkout in `.oma/upstream-lint`, use the upstream statement at revision de2aeaa76e5
as OMAStatements.S_oeis_a345877.
The upstream conjecture itself has a placeholder. The results here use
only the definition of a. Lean axiom checks for the five named results
above show only standard axioms.

```sh
work=$(mktemp -d)
mkdir "$work/OMAStatements"
git -C .oma/upstream-lint show de2aeaa76e5:statements/oeis-a345877.lean > "$work/OMAStatements/S_oeis_a345877.lean"
export LEAN_PATH="$work:$LEAN_PATH"
scripts/capped.sh lean -R "$work" -o "$work/OMAStatements/S_oeis_a345877.olean" "$work/OMAStatements/S_oeis_a345877.lean"
scripts/capped.sh lean -DautoImplicit=false problems/a345877/Return.lean
g++ -std=c++17 -Wall -Wextra -Werror -O3 problems/a345877/coverage.cpp -o "$work/coverage"
scripts/capped.sh "$work/coverage"
```
