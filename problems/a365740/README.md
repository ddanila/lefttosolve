# A365740 and increasing assignments to primes

The [last open step of R2](https://lefttosolve.com/p/oeis-a365740.R2.H2.R1.H2)
is still open. This page records a sufficient condition and a bounded test on
December 30. The current [source by @billylubanski](https://github.com/lefttosolve2/open-math-agents/blob/63c1812eeaee03589f608f81598f7857cf8c73d7/reductions/oeis-a365740.R2.H2.R1.lean#L514-L521)
has Git blob `7fd66740f955e83e6de6afd80237acc921f8c84c`.
Its [finite sibling](https://github.com/lefttosolve2/open-math-agents/pull/381813)
has already merged.

## What Lean checked

Write φ for Euler's totient. Exclude a label y when either y ≤ 31,983 and
φ(y) ≤ 30,900, or y ≤ 32,046 and φ(y) ≤ 16,006. A counterexample at n
would send every prime p in [31,957,n] to a later label y ≤ n, with labels
strictly increasing, their totients nondecreasing, φ(y) < p − 1 and both
excluded regions avoided.

[EvenLabels.lean](EvenLabels.lean) copies the exact H2 definition.
For even y, induction on the power of two in y gives 2φ(y) ≤ y.
Thus when y + 2 < 2p we can omit the bound φ(y) < p − 1 for an even
label. This includes every even y ≤ 63,911. `reduced_iff` proves both
directions of this simplification.

A more useful sufficient condition is `Coloring`. Give every remaining
composite y above 31,957 a prime color c(y) with 31,957 < c(y) ≤ y.
Require that totients strictly decrease when a color repeats. Then the
images of a counterexample all have different colors. Its assignment
followed by coloring would inject the finite set of primes in [31,957,n]
into itself, avoiding 31,957. This contradicts surjectivity.
`color_suffices` proves this implication in Lean. In particular it uses the
strict totient bound only to rule out prime labels.

Lean 4.33.1 checked the six declarations in 3.92 seconds with peak RSS
6,218,752 KiB and only propext, Classical.choice and Quot.sound.
The existence of a coloring on the entire infinite interval is an open
hypothesis.

## All endpoints through 100 million

[scan.cpp](scan.cpp) computes the three longest chain lengths below,
using only composite labels outside the two regions in every column.
The first test implements the rank scan suggested in the reduction.
For each prefix [31,957,n] let pⱼ be its j-th prime, counting from one.

* **Exact** requires yⱼ > pⱼ and φ(yⱼ) < pⱼ − 1.
* **Order** retains just yⱼ > pⱼ.
* **Free** drops both inequalities.

All three require increasing labels and nondecreasing totients. The scan
starts with an empty chain of final value zero. For each attainable
length j it stores the least final totient, which is nondecreasing in j
by truncation. For a new totient v, use the longest prefix with final
value at most v. The candidate length j is the position of the first
entry strictly larger than v. Shorter lengths already have a final value
at most v, so an update to them cannot help. If a rank test fails at j,
no longer length has a predecessor. Process primes as available ranks,
never as labels. This handles ties and delayed availability without
reusing a label.

For the free test color y by pⱼ₊₁ at the update to position j.
Every new value at an existing position is strictly smaller than the
previous one. The scan checks that pⱼ₊₁ is already available, giving
the coloring above on the entire tested prefix.

| n | Primes in interval | Exact | Order | Free |
| ---: | ---: | ---: | ---: | ---: |
| 32,046 | 9 | 8 | 8 | 8 |
| 32,296 | 34 | 33 | 33 | 33 |
| 420,000 | 31,963 | 31,645 | 31,646 | 31,646 |
| 32,723,968 | 2,012,294 | 1,976,101 | 1,976,101 | 1,976,101 |
| 100,000,000 | 5,758,028 | 5,646,984 | 5,646,985 | 5,646,985 |

Every endpoint passed, including those between rows. The last exact
slack of one was at 32,296. Dropping both tests gained at most nine
labels over the exact calculation. The near equality makes a uniform
estimate for the free test a useful next target. An asymptotic
equivalence alone does not give the needed sign. See [Tao, section 4.2](https://arxiv.org/pdf/2309.02325#page=17)
on a related difficulty with prime correlations for long totient chains.

## Replay

From this directory with assertions enabled, run

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror scan.cpp -o /tmp/a365740-scan
/tmp/a365740-scan 100000000
python3 compare.py
```

The first five columns are as above. The remaining columns give the last
endpoint with exact slack one, the first missing free color (zero if
none), the largest gain from dropping both restrictions, and how many
endpoints differ between Exact and Order. [compare.py](compare.py)
uses trial division, verifies the first 90 totients by counting coprime
integers, and compares the entire array of exact lengths with direct
backwards iteration over all ranks at all 1,344 endpoints through 33,300.
Only the implications and elementary bounds are formalized. The numerical
scan is independent evidence and earns no submission credit.
