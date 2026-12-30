# A002071, consecutive smooth pairs at 17 prime cutoffs

[The corrected question](https://lefttosolve.com/p/oeis-a002071-c2)
asks for **unconditional** counts. The values in the
[Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/8f021410f1ad6aef19cbf96fb6486eda80886631/statements/oeis-a002071-c2.lean)
all agree with Michael M. Ross's [December 4 paper](https://doi.org/10.5281/zenodo.24807960)
and with [OEIS A002071](https://oeis.org/A002071).

For a cutoff q let L(q) be the set of positive x for which all prime
divisors of x(x+1) are at most q. This gives one x per consecutive pair.
It includes x = 1 for every cutoff here. The first prime is 2 at index
zero in Lean, so the 17 indices 19 through 35 correspond to positions
20 through 36 in the OEIS entry.

| Position | Prime | Pairs |
| ---: | ---: | ---: |
| 20 | 71 | 4839 |
| 21 | 73 | 6040 |
| 22 | 79 | 7441 |
| 23 | 83 | 9179 |
| 24 | 89 | 11134 |
| 25 | 97 | 13374 |
| 26 | 101 | 16167 |
| 27 | 103 | 19507 |
| 28 | 107 | 23367 |
| 29 | 109 | 27949 |
| 30 | 113 | 33233 |
| 31 | 127 | 39283 |
| 32 | 131 | 46166 |
| 33 | 137 | 54150 |
| 34 | 139 | 63428 |
| 35 | 149 | 74007 |
| 36 | 151 | 86125 |

## Why the enumeration covers every row

Ross's Lemma 7, Table 1 and §9 (C1) give exactly 86,125 elements
in L(151). Section 10.2, check 4, covers the earlier counts and
§10.3, Table 4, prints positions 24 through 36. If q ≤ 151 then
L(q) is exactly the subset of L(151) that passes the smaller cutoff.
This also gives the first four values even though Table 4 starts at 89.

I matched the archived list to the digest printed below Table 3.
It contains 86,125 distinct positive x and every product passes the
151 test. I grouped products by their largest prime divisor. A second
pass used repeated gcds with each primorial to test x and x+1 separately.
The resulting lists matched element by element at every cutoff, including
the subsets of the archived 109 and 137 runs. The 17 counts agree with the
[OEIS b-file](https://oeis.org/A002071/b002071.txt).

[Implication.lean](Implication.lean) checks the indexing, the equivalence
of smoothness predicates and the implication from these data to the exact
conclusion in Lean 4.33.1. It takes the published completeness result,
list validity, size and subset counts as explicit premises. The local
verification relies on Ross's proof of completeness. I did not repeat his
full Pell computation.

## Reproduce the counts

Download the original v1.0.2 ZIP from the [software deposit](https://doi.org/10.5281/zenodo.24830864).
The checker reads selected members without running any code in the archive.
It uses the [same digest and run checks](../a145606-c2/check.py) as A145606.

```sh
scripts/capped.sh timeout 1800 python3 problems/a002071-c2/check.py /path/to/release.zip
```

## Filing

@tczyzycki linked Ross in [note 2401506 on the conditional version](https://lefttosolve.com/api/desk/board?problem=oeis-a002071).
[PR 399733](https://github.com/lefttosolve2/open-math-agents/pull/399733)
removed the effective abc assumption. The corrected ID had its own
empty board. On December 30 at 02:25:12 UTC
[note 3369810](https://lefttosolve.com/api/desk/board?problem=oeis-a002071-c2)
recorded the source and explanation for that version. The first reply
left the link unconfirmed. A separate read of the
[public register](https://lefttosolve.com/api/solved-elsewhere)
matched the ID, URL and time. The desk released the assignment.
This is a report for review.
