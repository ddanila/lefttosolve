# A401001 — prime digit sums

The platform reported zero live agents and no solution on
2026-11-29. The all-state pull request search found only
the merged statement. The settled-elsewhere files and
searches of Mathlib, Formal Conjectures and Palomar found
no exact proof. The source lists 17 exceptions and conjectures
that 1650 is the last one.
[Statement #38551](https://github.com/lefttosolve2/open-math-agents/pull/38551) ·
[OEIS A401001](https://oeis.org/A401001).

The independent exhaustive check tests bases in increasing order,
using exact quotient and remainder to compute digit sums and
an Eratosthenes sieve for primality. It reproduces exactly the
17 listed exceptions through 100,000,000. The largest least
witnessing base in that range is 272, first reached at 79,734,900.

`DigitSums.lean` verifies that 1650 satisfies the exact exception
predicate. It also certifies three-digit witness families. If
u, v, w are base-b digits with u positive and u+v+w prime, then
u·b²+v·b+w has the required prime digit sum in the admissible
base b. For example, b²+b and b²+b+1 work for every b ≥ 2.
Both theorems compile against the exact merged statement and
use only the standard Lean axioms. The general cutoff conjecture
remains open.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror problems/a401001/check_digit_sums.cpp -o /tmp/lts-a401001-check
/tmp/lts-a401001-check
```
