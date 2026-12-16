# A251413 and the two-step prime delay

The [OEIS conjecture](https://oeis.org/A251413) asks whether the
prime terms of the odd Yellowstone sequence occur in natural order.
Unlike [A351497](../a351497/README.md#prime-terms-occur-out-of-order),
this rule uses the previous two terms in their original order.

The [merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/115242)
proves that the first multiples of odd primes above five occur in
increasing order of the primes. If the first multiple of p is at s,
it has the form pq for an odd prime q dividing the term at s−2.
The remaining two obligations exclude a delay past s+2, separately
for q = 3 and q ≥ 5.

## A sufficient condition

At s+2, p is unused, shares a factor with pq, and is coprime to
the intervening term by the rule at s+1. A smaller eligible term
would have to be an odd multiple of q. Thus it suffices that every
positive odd multiple of q below p already appeared before s.
The proof of this sufficient condition for arbitrary s is open.
The original reduction allows exceptions when a smaller unused
multiple is still blocked at s+2.

## Exact finite replay

[prime_order.cpp](prime_order.cpp) checked ten million terms, matching
all 11,945 rows of the [reference table](https://oeis.org/A251413/b251413.txt)
on December 16, 2026. Every odd prime through 7,100,557 occurred in
order. For every new prime above five, the stronger condition held
at its first multiple, and the term two positions later was p.

| First multiple | Number of primes |
| --- | ---: |
| 3p | 483,049 |
| 5p | 4 |
| 7p | 1 |

The [shared search](../greedy_multiples.hpp) enumerates odd multiples
of each distinct prime factor of the penultimate term. It takes the
least unused candidate coprime to the last term. Cached lower bounds
skip only used values and values blocked by a divisor of the current
last term. The first 5,000 choices are also checked directly against
every smaller positive odd number. The sieve limit is a hard failure
if no admissible term is found within it.

Run from the repository root.

```sh
curl -fsSL https://oeis.org/A251413/b251413.txt -o /tmp/b251413.txt
g++ -O3 -std=c++17 -Wall -Wextra -Werror -pedantic problems/a251413/prime_order.cpp -o /tmp/a251413
scripts/capped.sh /tmp/a251413 < /tmp/b251413.txt
```

A later inversion would require an odd prime above 7,100,557 as its
smaller member, since the prefix contains all smaller odd primes and
no term repeats. The finite computation cannot settle that tail.
