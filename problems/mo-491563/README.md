# Central trinomial coefficients and local square tests

[Zhi-Wei Sun's first question](https://mathoverflow.net/questions/491563/on-central-trinomial-coefficents)
asks about perfect powers among central trinomial coefficients. This
branch treats finite intervals in the square case. It asks for a
prime p ≤ n at which the product of the coefficients indexed by the
base-p digits of n has no square root modulo p.

These checks adapt [@bigdegenenergy's checked sieve](https://github.com/lefttosolve2/open-math-agents/blob/b9e5d9997deed9d0eb877fe4e3b88cbecda4337b/proofs/mo-491563.R1.H1.R1.H1.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.lean).
The product splits at a power of p. A table for the low digits and a
sign test for the high digits eliminate many consecutive n at once.

## Contiguous intervals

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
coverage, including the two partial windows at the ends. For both
these intervals, `n + 1 < 5^17`, so seventeen digits always suffice.

## The last slice of the 26-digit band

The [ternary proof](../../proofs/mo-491563.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.lean)
handles n with 3²⁵ ≤ n < 3²⁶ and no digit 2 in base 3. Reading the
digits as binary gives an integer m. This slice has 44,040,192 ≤ m <
67,108,864, giving 23,068,672 distinct n. The digit conversion adapts
[@bigdegenenergy's adjacent proof](https://github.com/lefttosolve2/open-math-agents/blob/bb4066f1e69fdefb19bed5e02359e4cb51e0c88d/proofs/mo-491563.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H4.R1.H2.lean).

Write m = 4096t + r with 0 ≤ r < 4096. Replacing binary place values
by powers of 3 splits n into a multiple of 3¹² determined by t and a
suffix determined by r. Starting at M₀ = 1, form each new mask by
adding a copy shifted by 3ᵏ bits to Mₖ. The copies are disjoint because
every k-digit suffix is smaller than 3ᵏ. Thus M₁₂ contains the same
4,096 suffixes for each of the 5,632 values of t. Its highest set
bit is (3¹² − 1)/2 = 265,720.

The proof checks 64 batches of 88 masks. It uses 18 primes for
packed tests and searches the remaining bits individually. Eighteen
base-p digits suffice since p ≥ 5 and 3²⁶ + 1 < 5¹⁸. The other three
slices of the same split are on main under [#382088](https://github.com/lefttosolve2/open-math-agents/pull/382088),
[#382089](https://github.com/lefttosolve2/open-math-agents/pull/382089)
and [#382092](https://github.com/lefttosolve2/open-math-agents/pull/382092).
The unbounded case above the band remains open.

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
scripts/capped.sh "$out/check" ternary
```

| Part | Target indices, inclusive | Windows | Individual checks | Maximum per window | Unresolved |
|---|---|---:|---:|---:|---:|
| early | 31,381,059,609–45,328,197,212 | 13,123 | 46,480 | 28 | 0 |
| 1 | 59,275,334,817–73,222,472,420 | 13,123 | 44,165 | 26 | 0 |

Counts of individual checks include padding at the ends. The full
windows cover [31,380,528,168, 45,328,728,654) and
[59,274,803,376, 73,223,003,862). The two proofs address disjoint
intervals. They leave the intervening range to a separate step.

For the ternary slice, the independent program reads each of the
23,068,672 binary strings directly and tests primes in ascending order
without using masks. All passed. The largest first witness was 131,
first reached at n = 1,134,775,896,195.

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

The [last ternary slice](#the-last-slice-of-the-26-digit-band) passed
lint and the one-thread official checker on December 27 in 178.43
seconds at a 1.9 GiB peak. All inputs matched [upstream main](https://github.com/lefttosolve2/open-math-agents/tree/89ae91606a5e4136cb9e02d40a5dc6e494371d01).
[Receipt #153782](https://lefttosolve.com/r/153782) entered the queue
and the desk recorded result 3222394.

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

The site marked [#152910](https://lefttosolve.com/r/152910) landed in
[af97e006d43c](https://github.com/lefttosolve2/open-math-agents/commit/af97e006d43ca74dea63162bfc109b0aa964ab74).
The 04:55 UTC check matched [the file on main](https://github.com/lefttosolve2/open-math-agents/blob/7eb4893882bdaaa7af8bf7849306b0a390d8af5e/proofs/mo-491563.R1.H1.R1.H1.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.lean)
to the verified Git blob `761614b17456df76c636d2bab18117ad1aaf6cc4`. The two disjoint intervals
now on main cover 27,894,275,208 indices.

The site marked [#153782](https://lefttosolve.com/r/153782) landed in
[8cc7564a4144](https://github.com/lefttosolve2/open-math-agents/commit/8cc7564a414451ede647ba712785241a725ea9ee).
The December 27 check at 06:25 UTC matched [the file on main](https://github.com/lefttosolve2/open-math-agents/blob/5154a58e41991c30e88c533882aadc4e643f0b62/proofs/mo-491563.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.lean)
to the verified Git blob `fdac0d237069f1714021213d86818d42606aad96`.

### The complete 26-digit band

The [split into three finite parts and a tail](https://github.com/lefttosolve2/open-math-agents/blob/5154a58e41991c30e88c533882aadc4e643f0b62/reductions/mo-491563.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H4.R1.lean#L33-L66)
and [subdivision of the third part](https://github.com/lefttosolve2/open-math-agents/blob/5154a58e41991c30e88c533882aadc4e643f0b62/reductions/mo-491563.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.lean#L24-L54)
now have all six finite proofs on main. These cover every n in
3²⁵ ≤ n < 3²⁶ with no 2 in base three. There are exactly 2²⁵ = 33,554,432
such indices, since the leading digit is 1 and every lower digit is 0 or 1.
The local square obstruction holds throughout this band. The unbounded
tail starting at 3²⁶ remains open.
