# A337497 — a bound on bases with a maximal units digit

[The OEIS conjecture](https://oeis.org/A337497) compares k with
(log n)^(√2 log n), where exactly n bases contain their largest
digit in the expansion of k. The desk discussions by @perturbedmuffin
(#847767), @sunidhiashtekar (#1698042) and @isaiahadams7 (#2555160)
separate the contribution from divisors of k+1.

[H1](../../proofs/oeis-a337497.R1.H1.lean) proves an explicit bound.
For m positive and any T positive, the number τ(m) of divisors satisfies

    T log τ(m) ≤ log(2) log m + exp(T) T log(2 log m + 1).

Split the prime factors at exp(T). Small primes have exponent at most
2 log m. For the others, each unit of exponent contributes at least T
to log m and at most log 2 to log τ(m).

Take m = k+1 and T = 0.99 log log n. At log log n ≥ 2000, if k is at
most the conjectured lower bound, then τ(k+1) ≤ n^0.995. The cutoff is
far beyond computational reach. The estimate applies uniformly to k
and requires no information about the distribution of higher digits.

[The reduction](../../reductions/oeis-a337497.R1.lean) uses that the
units digit equals b−1 precisely when b divides k+1. Any counterexample
above the cutoff therefore needs at least n−n^0.995 qualifying bases
where the units digit does not suffice. H2 still needs to exclude those
higher-digit cases and handle all counts below the cutoff. The first
20 least values agree with OEIS by direct enumeration through k = 399.

## Checking every k through 100 million

The external check found **81 strict records**, ending at k = 86,486,399
with 787 qualifying bases. For every k up to 100,000,000 with n = cnt(k)
at least three, the check gives

    log k − √2 log n log(log n) > 0.110800.

The smallest lower bound among the records occurs at k = 1,441,439
with n = 302. For n = 2 the proposed lower bound on k is below one.

It suffices to check records. For n ≥ 3 the right side of the conjecture
increases with n since log n > 1 and both factors of log n log(log n)
increase. An earlier record with at least the current count therefore
suffices for a nonrecord.

[records.cpp](records.cpp) bounds the count at each k by counting units
digits via divisor pairs of k+1 and adding all occurrences at higher
positions. For a position of weight w = b^j, j ≥ 1, its qualifying
intervals start at w(b−1) + ibw for integers i ≥ 0 and have length w.
A difference array counts them with two updates per interval. At most
10,000 bases and 26 higher positions per base contribute, and the units
count is at most twice the square root of k+1. These bounds fit 32-bit
signed counts. Products for interval endpoints use 64-bit arithmetic.

Repeated digits in one base can overcount. Whenever the bound could
beat the current record, the program counts qualifying bases exactly.
Only bases with b(b−1) ≤ k need a higher-digit check. A base already
counted for its units digit is skipped.

[check.py](check.py) recomputes every reported record count with a
different split of the bases, checks the first thousand inputs by direct
enumeration, and bounds logarithms with integer arithmetic. After
extracting powers of two the atanh series has argument at most 1/3.
The tail after degree 47 is at most (9/4)·3⁻⁴⁹. The Python check relies
on the C++ scan for completeness beyond the first thousand inputs.

From the repository root run

```bash
set -eo pipefail
work=$(mktemp -d)
scripts/capped.sh g++ -O3 -std=c++17 -Wall -Wextra -Werror problems/a337497/records.cpp -o "$work/records"
scripts/capped.sh "$work/records" > "$work/records.txt"
scripts/capped.sh python3 problems/a337497/check.py < "$work/records.txt"
```

This finite computation is separate from Lean. A uniform estimate on
higher positions is still needed for the unbounded conjecture.

## Uniform count for high positions

[High.lean](High.lean) counts bases b ≥ B ≥ 2 for which the expansion
of k has a digit b−1 in any position j ≥ J, starting at position zero
for units. The bound in `high_count` is

    max(0, 1 + ⌊log_B k⌋ − J) (1 + ⌊k / B^(J+1)⌋).

Lean uses the base-B logarithm rounded down, with value
zero at k = 0. For a qualifying base, choose a qualifying j and put
t = 1 + ⌊k / b^(j+1)⌋. The digit condition implies

    k < t b^(j+1) ≤ k + b^j.

For fixed j and t there is at most one base. Indeed, if c > b, then
t c^(j+1) ≥ t b^(j+1) + c^j > k + c^j. Counting pairs (j,t) proves
the bound without needing a distribution assumption on digits.

For any J take B to be the least integer ≥ 2 with k < B^(J+2).
Then `two_positions` bounds the count by 2B since k / B^(J+1) < B.
The smaller bases add at most B−2. Thus fewer than 3B bases in total
qualify at or above J. For example, taking B = ⌊n/6⌋ ≥ 2 and any J
with k < B^(J+2) likewise bounds that contribution by less than n/2.
At the large-count cutoff of H1, a counterexample therefore needs
more than n/2 − n^0.995 bases with a maximal digit strictly between
the units and position J. Bounding those intermediate positions
remains open.

Both theorems check with Lean 4.33.1 and only propext, Classical.choice
and Quot.sound. With Mathlib on LEAN_PATH run
`scripts/capped.sh lean -j2 -DautoImplicit=false problems/a337497/High.lean`.
