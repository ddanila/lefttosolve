# A400649 — Newton first-hit differences

The platform reported zero live agents and no solution on
2026-11-29. The all-state PR search found only the merged
statement. Searches of the settled-elsewhere files, Mathlib,
Formal Conjectures and Palomar found no matching proof.
The exact target asks for infinitely many adjacent indices
where the first-hit time decreases by one.
[Merged statement #47241](https://github.com/lefttosolve2/open-math-agents/pull/47241) ·
[OEIS A400649](https://oeis.org/A400649).

For a state q+d, one step leaves the gap
`floor(d² / (2(q+d)))`. This function is increasing in d
and decreasing in q. Positive gaps strictly decrease along
an orbit, so a first hit always exists.

The gaps at q and q+1 can be coupled. If the gap at q is at
most one greater than the gap at q+1, it stays within that
bound after another step. The reason is that the comparison
between gap functions at d+1 and d has a common denominator,
and the numerator difference is smaller than that denominator.
When q+1 hits its root, q therefore needs at most one more step.
For the other direction, the first step at q+1 leaves a gap
no greater than the initial gap at q for q ≥ 2. Monotonicity
then gives the reverse bound, with q = 1 checked directly.

Lean verifies both bounds against the exact merged statement.
Consequently the target is equivalent to infinitely many
strict decreases of any size. The infinitude remains open.
The local Python check verifies the first two dip indices
by exhaustive search through q = 99,999 and checks the first
14 published examples individually by exact arithmetic.

Run `python3 problems/a400649/check_dips.py` to reproduce the check.

## Backward thresholds

Let L(q,k) be the largest initial gap that reaches zero in k
steps. Lean verifies L(q,0) = 0 and the recurrence
L(q,k+1) = t + isqrt(t² + 2qt − 1), where t = L(q,k) + 1.
The subtraction of one comes from the strict inequality before
taking the integer square root. The exact platform statement is
equivalent to infinitely many q for which some k satisfies both
q²−q > L(q,k) and (q+1)²−(q+1) ≤ L(q+1,k). The checker compares
the backward recurrence with direct iteration throughout the
tested prefix and at both indices of every listed dip.

## Rounding window for a dip

Lean bounds the difference between the unrounded real gap E
and the integer gap D by 0 ≤ E−D < 2 at every iteration.
The real gap update is increasing and contracts differences
by a factor at most one half, and each integer step rounds
down by less than one. The real gap at the same iteration
is nondecreasing in q, by scaling the initial gap and the
update by q.

At a dip's earlier first-hit time, the integer gap at q is
positive and the one at q+1 is zero. Both real gaps must
therefore lie in [1,2). Lean also gives the closed-form ratio
E/(2q+E) = ((q−1)/(q+1))^(2^k) at iteration k. This supplies
a necessary window for a dip in terms of q and k alone.
Whether dips occur infinitely often remains open.

The final step gives a sharper bound. If the integer gap at a
positive iteration is zero for root Q, the preceding integer
gap is at most 1 + isqrt(2Q). The preceding real gap exceeds
the integer gap by less than two. At this scale the real update
contracts the difference more strongly than the global
one-half bound. The real gap at the hit is strictly less than
1 + (2·isqrt(2Q)+4)/Q.

For a dip at q, use Q = q+1. The real gap at q is at least one
and no greater than the one at q+1, so both must fit in this
shrinking interval above one. Lean checks the bound without an
asymptotic assumption.

## Exact criterion when the final threshold stays fixed

Write M(q) = 1 + isqrt(2q) for the largest gap that goes to
zero in one step. When M(q+1) = M(q), Lean proves that a dip
occurs exactly when the two trajectories simultaneously reach
gaps M(q)+1 at q and M(q) at q+1. The coupling forces these
adjacent gaps immediately before the earlier hit. Conversely
that pair forces the adjacent first-hit times. Twelve of the
first fourteen listed dips satisfy the threshold hypothesis,
and the Python check verifies the exact gap pair at each.

The C++ scan exhaustively verifies that the first three dips
are at 1984, 45904 and 29977903, with no further dip between
adjacent roots up to 30,000,000.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror problems/a400649/scan_prefix.cpp -o /tmp/lts-a400649-scan
/tmp/lts-a400649-scan
```
