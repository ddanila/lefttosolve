# A047837 Honaker triangles

A322048 is set aside at the all-scale annular bound. For this candidate,
the statement [#38222](https://github.com/lefttosolve2/open-math-agents/pull/38222)
merged on November 29, 2026. A search of pull request titles in all states
found only the statement for A047837 and no matches for A047873. The
platform showed zero live agents and no solution for either identifier.

Neither identifier nor “Honaker” matched the five settled-elsewhere
registries at platform commit `c8e58da45046111fb74d8160ba4790095ee8414e`.
The local platform mirror showed only unrelated Ramsey proof references.
Searches by exact IDs, name, and Lean proof found no matching prior
formalization. The library search so far is bounded. The original
[OEIS entry](https://oeis.org/A047837) reports agreement with the proposed
bound for n < 365 and calls general equality a conjecture. The linked
construction literature needs further review.

For any feasible triangle and any r, the rows of sizes r through n
contain m = T(n) − T(r−1) distinct positive integers. Their total is
at least T(m), so the common row sum is at least
ceil(T(m)/(n−r+1)). Taking the maximum gives the proposed lower bound.
The missing direction is a construction attaining that maximum.

Run `python3 problems/a047837/check.py` with SciPy to find witnesses
independently for n = 1 through 8. The binary constraints assign each
positive integer at most once and fix each row size and sum. The
script verifies the resulting witnesses using integer arithmetic.
It obtains 1, 3, 8, 15, 27, 43, 65, 94, proving optimality at these
eight sizes by the lower bound above.
