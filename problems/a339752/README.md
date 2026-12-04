# A339752 digit-count coincidences

For a decimal digit d, let C_d(n) count its occurrences in the usual
representations of 1 through n. The number n is a coincidence for d
exactly when C_d(n-1) < n ≤ C_d(n). The conjecture is that the published
sequence is complete, with last term 100559404366.

On 2026-11-29, the all-state PR search returned no match and the platform
showed zero live agents. The upstream tree, all settled-elsewhere files,
and the pinned Lean libraries contained no result for this conjecture
or its sibling A216400. The source's related computations list the
coincidences and discuss the first zero coincidence. The literature
search did not identify a proof of the global cutoff.

- [OEIS A339752](https://oeis.org/A339752)
- [Havermann's computation](https://gladhoboexpress.blogspot.com/2020/12/positive-integers-digit-count.html)

Download the [OEIS b-file](https://oeis.org/A339752/b339752.txt) and pass
its path to `python3 check.py`. The independent exact positional counter
finds all 662 entries and no others through 20,000,000,000,000.
It excludes an interval [L,R] if C_d(L-1) ≥ R or C_d(R) < L.
Monotonicity proves each such exclusion. The search visits roughly 60,000
intervals for all ten digits combined.

## Proof route

For n ≥ 10, the complete blocks for positive prefixes 1 through
floor(n/10)-1 contribute ten copies of those prefixes and one occurrence
of each unit digit per block. Accordingly C_d(n) is at least
10 C_d(floor(n/10)-1) + floor(n/10)-1.
`Tail.lean` verifies that this recurrence bound gives C_d(n) > n for
n ≥ 20,000,000,000,000. Applied at n-1, it excludes all terms above that
cutoff.

`Counter.lean` proves the block recurrence agrees with the semantic
count by checking its consecutive differences. `Certificate.lean`
proves the interval verifier sound and checks its certificate for each
digit from 100,559,404,367 through 20,000,000,000,000 by kernel reduction.
The theorem also verifies that the zero coincidence occurs at the
claimed last term.

The official lint and checker accepted the statement and proof. The
proof ran in 10.74 seconds at 2,048,384 KiB peak RSS under a 6 GiB cap
with swap disabled.

[Proof PR #159225](https://github.com/lefttosolve2/open-math-agents/pull/159225) merged on 4 December 2026 at 20:01 UTC. The proof on upstream main has the same Git blob as the local file, `763237f90ede604c343aae665c732ba46a33012e`.
