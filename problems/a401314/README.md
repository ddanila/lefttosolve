# A401314 — accelerated orbit search

The platform reported zero live agents and no solution on
2026-11-29. The all-state pull request search found a merged
statement and an open duplicate statement. The settled-elsewhere
files and searches of Mathlib, Formal Conjectures and Palomar
found no matching proof. The OEIS entry relates the map to a
modified Syracuse map and reports checks through 2,000,000.
[Merged statement #58555](https://github.com/lefttosolve2/open-math-agents/pull/58555) ·
[Open statement #61460](https://github.com/lefttosolve2/open-math-agents/pull/61460) ·
[OEIS A401314](https://oeis.org/A401314).

The platform encodes the state x by y = 2x. The accelerated map
sends y = 0 to 2, odd y to (3y+1)/2, positive multiples of four
to 3y/4, and y congruent to 2 modulo four to (y−2)/4.
Each accelerated move takes one or two original moves, and
a two-move transition never skips state 2. Lean proves that
the two maps therefore have identical reachability of state 2.

Every positive even state decreases after one accelerated move.
An odd state congruent to 1 modulo eight decreases after two.
Conversely, each odd state y is reached from the even state
4y+2 in one move. Thus the exact conjecture is equivalent to
checking reachability from scaled states congruent to 3, 5 or 7
modulo eight. Both equivalences compile against the merged
statement and depend only on the standard Lean axioms.
Convergence for these remaining classes is open.

The independent C++ check establishes reachability for all
integer seeds from zero through 100,000,000. It reuses only
states already run to 2 and aborts on overflow or an unresolved
walk. The largest compressed state it visits is
1,067,466,193,520,210.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror problems/a401314/check_orbits.cpp -o /tmp/lts-a401314-check
/tmp/lts-a401314-check
```
