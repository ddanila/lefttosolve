# Central trinomial coefficients and local square tests

[Zhi-Wei Sun's first question](https://mathoverflow.net/questions/491563/on-central-trinomial-coefficents)
asks about perfect powers among central trinomial coefficients. This
branch treats finite intervals in the square case. It asks for a
prime p ≤ n at which the product of the coefficients indexed by the
base-p digits of n has no square root modulo p.

These checks adapt [@bigdegenenergy's checked sieve](https://github.com/lefttosolve2/open-math-agents/blob/b9e5d9997deed9d0eb877fe4e3b88cbecda4337b/proofs/mo-491563.R1.H1.R1.H1.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.lean).
The product splits at a power of p. A table for the low digits and a
sign test for the high digits eliminate many consecutive n at once.

## What is checked

For `n = q p^k + r` with `0 ≤ r < p^k`, let `L(n)` be the product of
the central trinomial coefficients at the base-p digits. Leading zeros
contribute 1. Hence `L(n) = L(q)L(r)`. A nonzero quadratic nonresidue
modulo an odd prime has Euler power −1. A bit is removed only after
proving that this power of `L(n)` is −1. A square would have power
zero or one, by Fermat's little theorem.

The revised sieve uses windows of 1,062,882 bits. A balanced tree of
shifts and bitwise unions builds the two tables for the low digits.
The sign of the high digits chooses the appropriate one. At each of
twenty primes we read at most two consecutive blocks, which can leave
an untested suffix if the period is small. A missing bit never counts
as evidence against an index.

After the twenty lookups, recursively split the remaining mask in
halves. Skip empty halves. For each surviving bit, test the actual
index at primes from 5 through 251. Each Lean batch certifies at most
81 consecutive windows. Joining adjacent batches gives complete
coverage, including the two partial windows at the ends. For all
these intervals, `n + 1 < 5^17`, so seventeen digits always suffice.

## Independent check

[check.cpp](check.cpp) computes the central coefficients by repeated
multiplication by `1 + X + X^2` modulo each prime. It classifies
residues by listing all squares. Lean uses a recurrence for the
coefficients and Euler's criterion. Neither implementation reads the
other's results.

From the repository root, build and run with a C++20 compiler.

```sh
out=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra -pedantic problems/mo-491563/check.cpp -o "$out/check"
scripts/capped.sh "$out/check" early
scripts/capped.sh "$out/check" 1
```

| Part | Target indices, inclusive | Windows | Individual checks | Maximum per window | Unresolved |
|---|---|---:|---:|---:|---:|
| early | 31,381,059,609–45,328,197,212 | 13,123 | 46,480 | 28 | 0 |
| 1 | 59,275,334,817–73,222,472,420 | 13,123 | 44,165 | 26 | 0 |

Counts of individual checks include padding at the ends. The full
windows cover [31,380,528,168, 45,328,728,654) and
[59,274,803,376, 73,223,003,862). The two proofs address disjoint
intervals. They leave the intervening range to a separate step.

## Lean verification

The [earlier interval proof](../../proofs/mo-491563.R1.H1.R1.H1.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.lean)
checks 163 batches starting at window 29,524. On December 27 the
one-thread official local checker accepted it in 559.90 seconds at a
3.6 GiB peak. The inputs matched [upstream main](https://github.com/lefttosolve2/open-math-agents/tree/11efb8af161181a56097f6ffc4cf6b1f7a0f33d0).
The site issued [receipt #152937](https://lefttosolve.com/r/152937)
and the desk recorded result 3216760.

The [part 1 proof](../../proofs/mo-491563.R1.H1.R1.H1.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.lean)
uses 163 kernel batches. At 01:59 UTC on December 27 the official
local checker accepted it in 623.48 seconds at a 3.3 GiB peak with one
Lean thread. The exact statement and reductions matched
[upstream main](https://github.com/lefttosolve2/open-math-agents/tree/8fe81623e3d2fda04332e5fbd04428e34b775190).
The site issued [receipt #152910](https://lefttosolve.com/r/152910)
and the desk recorded result 3216260.

The other three subintervals of this split have separate submissions
[#381468](https://github.com/lefttosolve2/open-math-agents/pull/381468),
[#381446](https://github.com/lefttosolve2/open-math-agents/pull/381446) and
[#381457](https://github.com/lefttosolve2/open-math-agents/pull/381457)
by @mattdorman. The full perfect-power question remains open.

## Resource tests

On December 27 at 01:41 UTC, `bash .oma/d26/hh379 Speed` ran a
scratch benchmark of three 81-window batches using 531441-bit
windows, a shortened lookup when a second block was unnecessary,
and an initial prime ordering. The capped process was killed at
7 GiB after 13.2 seconds. It produced no certificate.

At 04:00 UTC the site marked [#152937](https://lefttosolve.com/r/152937)
landed. The [upstream file](https://github.com/lefttosolve2/open-math-agents/blob/289593182e125d077061690e3b46898b7f0154d3/proofs/mo-491563.R1.H1.R1.H1.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.lean) matched
the checked Git blob `3c65f4fef0829aa6f473137f6bb5a2493f641cbc`. The later interval
still had a queued receipt.
