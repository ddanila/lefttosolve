# A401737 R1.H1 strip screen

The [reduction](https://github.com/lefttosolve2/open-math-agents/pull/143738) shows that the diagonal color is at least (k) exactly when each color below (k) has an earlier matching diagonal and row entry. H1 asks for the bound seven on both progressions (n \equiv 29,30 \pmod{32}) from (n=110).

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/82077) asks whether every nonnegative color occurs on the diagonal. The earlier finite screen found first occurrences of colors 0 through 10 at 0, 1, 3, 6, 12, 22, 28, 47, 102, 118, and 239. It also checked the color-zero characterization by bitwise disjointness through coordinate 240 and found that doubling does not preserve all colors, since `T(3,2) = 1` and `T(6,4) = 2`.

The exact mex replay through column 2,048 matched all 2,049 corresponding entries in the [diagonal b-file](https://oeis.org/A401736/b401736.txt). All 122 progression columns had color at least seven. The first matching column for H2 at threshold 14 was 1,822, and no column in the checked range matched through color 15.

For H1, the strip with row indices from 0 to 30 repeated with period 32 from column 109. The following entries give fixed earlier positions for each of the seven colors on either progression.

| Residue | Color 0 | Color 1 | Color 2 | Color 3 | Color 4 | Color 5 | Color 6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 29 | 0 | 1 | 5 | 11 | 13 | 25 | 29 |
| 30 | 0 | 2 | 5 | 6 | 14 | 22 | 30 |

The recurrence in this strip depends on at most the preceding 30 columns and on earlier rows in the current column. Equal windows of 30 successive columns starting at 109 and 141 therefore propagate by induction. A finite table through column 170 suffices to check these windows, and the witness rows need only be checked for representatives 125 and 126. The [sibling reduction](https://github.com/lefttosolve2/open-math-agents/pull/128309) contains the finite-window propagation and packed mex replay lemmas. Its certified strip concerns a different assertion. The exact H1 proof still needs Lean verification.

The all-state PR search found no exact H1 proof. The upstream tree, six settled lists, and pinned external libraries contained no exact match, and the live brief showed zero agents working on H1. The literature search found the [sequence definition and numerical data](https://oeis.org/A401737).

Compile and run the numerical screen with `c++ -O3 -Wall -Wextra -Werror problems/a401737/screen.cpp -o /tmp/a401737-screen` and `/tmp/a401737-screen`.

Generate the proof with `python3 problems/a401737/generate_proof.py`. The output matches the archived proof byte for byte and has SHA-256 `a063c841f065fb02cae26d5a1f96db51ba37bbfaaed5bea93b67556648b2b43d`. The official checker accepted it in 66.80 seconds with only `propext`, `Classical.choice`, and `Quot.sound`.

The upstream proof merged in [#213067](https://github.com/lefttosolve2/open-math-agents/pull/213067). The official length counter measured 12,363 for our proof and 16,068 for the merged one. The current stock checker accepted our exact blob in 56.13 seconds. The existing [PR #188575](https://github.com/lefttosolve2/open-math-agents/pull/188575) modified only that proof file on verified upstream base `03e1ac3268`. The replacement merged at 01:55:27 UTC on 7 December after its workflow passed. The exact proof blob was verified on upstream main.
