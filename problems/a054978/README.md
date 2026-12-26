# Shifts in the lucky-number sieve

This [finite step](https://lefttosolve.com/p/oeis-a054978.R1.H1.R1.H2.R1.H1)
of [A054978](https://oeis.org/A054978) asks for a disagreement modulo four
between [lucky numbers](https://oeis.org/A000959) at indices j and j + 2^m,
where 0 ≤ j ≤ 2^m and 6 ≤ m ≤ 20. Both indices start at zero.

## Witnesses

The first four starting positions suffice. A second calculation using a
Fenwick tree to delete every r-th survivor from the first nine million odd
numbers left 1,055,545 entries and reproduced every pair below.

| m | j | lucky(j) | lucky(j + 2^m) |
| ---: | ---: | ---: | ---: |
| 6 | 1 | 3 | 361 |
| 7 | 0 | 1 | 819 |
| 8 | 2 | 7 | 1857 |
| 9 | 2 | 7 | 4105 |
| 10 | 2 | 7 | 9081 |
| 11 | 0 | 1 | 19771 |
| 12 | 0 | 1 | 42979 |
| 13 | 2 | 7 | 92869 |
| 14 | 1 | 3 | 199153 |
| 15 | 1 | 3 | 425257 |
| 16 | 0 | 1 | 904227 |
| 17 | 0 | 1 | 1915411 |
| 18 | 3 | 9 | 4044271 |
| 19 | 3 | 9 | 8513539 |
| 20 | 2 | 7 | 17872789 |

## Verifying the ranks

The [Lean proof](../../proofs/oeis-a054978.R1.H1.R1.H2.R1.H1.lean) starts
from the definition in the statement. A sieve step with threshold r
deletes every r-th entry. A boundary with x entries before it moves to
x − ⌊x/r⌋. In reverse, survivor i came from position i + ⌊i/(r−1)⌋.
These formulas also handle a block that starts partway through a group.

Pack odd values into 21-bit fields. To delete every r-th field efficiently,
split at a multiple of r−1 output fields and compress the two parts
separately. Truncating the input of the left recursive call matters.
Keeping the whole suffix exhausted the 7 GiB limit in an early experiment.
The proof of `digit_squeeze` checks the resulting index map for every field.

1. Sieve the first 37,574 odds for 796 stages. The 6,769 survivors form
   the table of small thresholds. The next one, 6,783, exceeds the
   length of this list, so these entries have stabilized.
2. Apply the first 6,767 thresholds to 524,300 odds in 33 blocks. At
   that point the next threshold is 75,147 and just 75,127 entries
   survive, ending at 1,048,585. All these values have stabilized too.
3. For each of the fifteen requested positions, read the blocks of
   thresholds backwards. Each step restores the input rank of the
   survivor. At stage zero the rank i has value 2i + 1. The last checked
   threshold already exceeds the largest query plus one, so later
   stages cannot change any answer.

The table and each boundary rank are checked by the kernel. The independent
calculation supplies no assumptions. The argument leaves shifts beyond
2^20 and the bound on the iterated difference rows open.

On December 26 the official checker accepted the file in 220.99 seconds
with a 6.6 GiB peak using one Lean thread. Left to Solve queued
[receipt #150084](https://lefttosolve.com/r/150084).

Receipt #150084 landed in [`c578c6645fdc`](https://github.com/lefttosolve2/open-math-agents/commit/c578c6645fdc8dc185b607370344e78aa9421956).
The checked bytes matched that commit and main on December 26.
