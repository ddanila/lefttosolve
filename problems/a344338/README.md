# A344338 — equal sums of consecutive powers

[OEIS A344338](https://oeis.org/A344338) asks whether two distinct intervals
of at least two consecutive positive integers can have the same sum of
n-th powers for n ≥ 4. The entry records Bert Dobbelaere's bound above
10²⁴ for n = 4. The unbounded question remains open here.

The upstream reduction [R1](https://github.com/lefttosolve2/open-math-agents/blob/de2aeaa76e526ccd456a17414c5dd8fea5aed710/reductions/oeis-a344338.R1.lean)
separates equal lengths from unequal lengths. The equal-length proof H1
has landed. The results below address H2.

**The search found no collision at any total N ≤ 10²⁷ for any n ≥ 4.**
This bound is 1,000 times the fourth-power bound quoted in the entry.
The two C++ programs checked 71,588,399,521 representations, counting each
exponent separately. Equal totals across different exponents are allowed.

| Exponent | Representations checked |
| --- | ---: |
| 4 | 70,522,835,663 |
| 5 | 1,010,714,690 |
| 6 | 48,688,949 |
| 7 through 89 | 6,160,219 |
| 90 and above | 0 |

Lean independently proves the bound for all n ≥ 11. The conclusion for
4 ≤ n ≤ 10 relies on the C++ checks.

## Kernel verification for exponents 11–17

[Finite.lean](Finite.lean) extends `tail` to `extendedTail`. Each row
lists the sums of all nonempty intervals ending at d. Extending the
previous row by dⁿ and including the singleton generates every entry.
A merge tree preserves the entries even if its comparison budget runs
out. Lean checks strict increase of the result by kernel reduction.
After cancelling any overlap, a collision would put the same sum in
two rows with distinct endpoints. Both endpoints fit in the table
because the next power exceeds 10²⁷.

At n = 11 the table contains 40,470 sums ending at or below 284.
The n = 10 trial with 125,751 sums exited 137 under the 7 GiB cap
(`bash .oma/pass299/lean .oma/pass299/bench.lean`, testing
`check 10 501 9` with recursion depth 500000). Observed RSS reached
10,687,084 KiB including shared mappings. The exact peak was unavailable.
A smaller check could partition endpoints into blocks and prove disjointness
for every pair of blocks. The finite upstream obligation still needs all
seven lower exponents.

## A single exponent for each shape

Write B(a,u,n) for the sum of n-th powers on [a,a+u), and put b = a+u.
[Collision.lean](Collision.lean) proves the following statements against
the upstream definition of H2.

1. Cancel any overlap. It suffices to compare [a,b) with [c,c+v) where
   0 < a, 0 < v < u, b ≤ c and c+v−b ≥ 2. A one-term upper interval
   is possible only across a gap. Conversely one can fill the gap on
   both sides to recover two valid intervals of different lengths.
2. Once B(a,u,n) ≤ B(c,v,n), the inequality becomes strict at every
   higher exponent. Multiplication by the base scales every lower term
   by less than c and every upper term by at least c.
3. At a collision, (n+1)v < c. Indeed, summing
   (n+1)iⁿ ≤ (i+1)ⁿ⁺¹ − iⁿ bounds the whole lower block strictly
   below cⁿ⁺¹/(n+1). The upper block contributes at least vcⁿ.
4. Thus there is a least exponent k ≥ 4 where the upper sum catches up,
   with k ≤ max(4, floor(c/v)). The theorem `single` proves that H2 is
   equivalent to strict inequality at this first crossing for every
   shape. Binary search suffices for fixed endpoints.

The additional bound `geometric` gives v bⁿ < (v+1)(b−1)ⁿ at a collision.
Shift the lower interval by one. The pointwise inequality
i b ≤ (i+1)(b−1) controls the change of the sum, and the discarded
first term is positive. Since v ≥ 1, any b with bⁿ ≥ 2(b−1)ⁿ is excluded.
The ratio only grows at smaller b and larger n.

## The Lean bound for large exponents

For n ≥ 19 the ratio test at d = 27 already excludes b ≤ 27 since
27¹⁹ ≥ 2·26¹⁹. Thus c ≥ b ≥ 28, forcing a total at least 28¹⁹ > 10²⁷.
For n = 18, a total at most 10²⁷ forces c ≤ 31. The inequality 19v < c
forces v = 1, so b ≤ c−1. But the lower sum is strictly below
b¹⁹/19 ≤ (c−1)¹⁹/19 ≤ c¹⁸. Lean checks the last inequality for the
32 possible values of c by kernel reduction. The theorem `tail` combines
these cases. The interval shapes above the ceiling remain unbounded.

## Checking finite ranges

[search.cpp](search.cpp) merges one strictly increasing stream for each
length. It tests adjacent totals for equality and independently counts
valid intervals by a sliding window over the right endpoints. The controls
reproduce the first collisions at 9, 365 and 33075 for exponents 1, 2 and
3. For n ≥ 5, each endpoint is at most 251188 under the ceiling 10²⁷.
A prefix sum is at most 252000 times the ceiling, within unsigned 128 bits.
At n ≥ 90 even 1 + 2ⁿ is too large.

[fourth.cpp](fourth.cpp) covers n = 4 by partitioning totals into disjoint
bands (low, high]. Each fixed length gives an increasing sequence, so
two binary searches give the exact range of starts in a band. The program
stores a deterministic 64-bit key for each sum. Equal sums necessarily
give equal keys in the same band and group. **Any** repeated key aborts
the run, including a hash collision between unequal values. No probability
assumption is needed to conclude uniqueness from a successful run.
The right-endpoint count independently checks the total number of intervals.
There are fewer than six million candidate endpoints. Both the prefix sums
and the intermediate products in the band calculation fit in 128 bits.
Only the unsigned key mixing uses wraparound.

## Reproduction

Run from the repository root with GCC and OpenMP.

```sh
work=$(mktemp -d)
g++ -std=c++17 -Wall -Wextra -Werror -O3 -fopenmp problems/a344338/fourth.cpp -o "$work/fourth"
g++ -std=c++17 -Wall -Wextra -Werror -O3 problems/a344338/search.cpp -o "$work/search"
scripts/capped.sh "$work/fourth"
scripts/capped.sh "$work/search"
```

For the Lean checks use Lean 4.33.1 with the matching Mathlib already
on the search path and the upstream repository at `.oma/upstream-lint`.

```sh
work=$(mktemp -d)
mkdir "$work/OMAStatements" "$work/OMAReductions"
rev=de2aeaa76e526ccd456a17414c5dd8fea5aed710
s="$work/OMAStatements/S_oeis_a344338"
r="$work/OMAReductions/R_oeis_a344338_R1"
git -C .oma/upstream-lint show "$rev:statements/oeis-a344338.lean" > "$s.lean"
git -C .oma/upstream-lint show "$rev:reductions/oeis-a344338.R1.lean" > "$r.lean"
export LEAN_PATH="$work:$LEAN_PATH"
scripts/capped.sh lean -R "$work" -o "$s.olean" "$s.lean"
scripts/capped.sh lean -R "$work" -o "$r.olean" "$r.lean"
scripts/capped.sh lean -DautoImplicit=false -R problems/a344338 -o "$work/Collision.olean" problems/a344338/Collision.lean
scripts/capped.sh lean -j3 -DautoImplicit=false -R problems/a344338 problems/a344338/Finite.lean
```

The upstream statement contains a placeholder for the conjecture. The
local theorems use its definitions and the type of the remaining obligation.
Lean reports only propext, Classical.choice and Quot.sound for `single`,
`geometric`, `criterion`, `first`, `crosses`, `lower`, `tail` and `extendedTail`.

## Submitted first-crossing reduction

[Receipt 95148](https://lefttosolve.com/r/95148) combines the crossing
and large-exponent arguments in [one reduction](../../reductions/oeis-a344338.R1.H2.R1.lean).
After overlap cancellation, the lower interval starts at a, has length u
and ends before c. The upper interval starts at c and has length v.
Only the least exponent k ≥ 4 where the upper sum catches up can give
equality. The proof also enforces both the cutoff and ratio tests.

Adding the gap back gives a lower interval of length c−a. Its sum
determines which obligation remains. H1 covers sums through 10²⁷ and
exponents 4 through 17. The computation above supports H1, which still
needs a Lean proof. The checker verifies the exclusion for larger
exponents in that range of sums. H2 covers sums above 10²⁷.
