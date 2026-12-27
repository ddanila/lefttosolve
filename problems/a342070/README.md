# The last reversal in A342070

The largest integer k for which (2k, 3k] contains more primes than
(k, 2k] is **1323**. The counts at k = 1323 are 167 and 166,
respectively, from π(1323) = 216, π(2646) = 382 and π(3969) = 549.
This is the assertion in [OEIS A342070](https://oeis.org/A342070)
and in the [Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/2e005b9c7f407461df7fe8fd6defb5fe6a866a3d/statements/oeis-a342070.lean).

## The published estimate matches the remaining hypothesis

Write θ(t) for the sum of log p over primes p ≤ t. Lowell Schoenfeld,
[*Sharper bounds for the Chebyshev functions θ(x) and ψ(x). II*](https://doi.org/10.1090/S0025-5718-1976-0457374-X),
Mathematics of Computation 30 (1976), 337–360,
[Theorem 7\*, equation (5.6\*), page 357](https://electronicsandbooks.com/edt/manual/Magazine/M/Mathematics%20of%20Computation/1960-2002/pdf/1976_v030_n134/2005976.pdf#page=21),
proves for every real t ≥ 758711 that

    |θ(t) − t| < 0.0239922 t / log t.

The cutoff is inclusive. Since log t is positive there, this implies
the bound with ≤ and 0.024 in [R2.H1](https://lefttosolve.com/p/oeis-a342070.R2.H1).
The estimate is unconditional.

## How the two ranges meet

For 1324 ≤ k ≤ 758710, [@Typelin's merged H2 proof](https://github.com/lefttosolve2/open-math-agents/blob/2e005b9c7f407461df7fe8fd6defb5fe6a866a3d/proofs/oeis-a342070.R2.H2.lean#L942)
checks that π(3k) + π(k) ≤ 2π(2k). It also checks the strict reversal
at 1323.

For k ≥ 758711, [@brownjasonlee's reduction](https://github.com/lefttosolve2/open-math-agents/blob/2e005b9c7f407461df7fe8fd6defb5fe6a866a3d/reductions/oeis-a342070.R2.lean#L205)
uses partial summation. Here is why the estimate suffices. Put
L = log k ≥ 13 and E(t) = θ(t) − t. Over either interval (a, b],
the difference between the prime count and the integral of 1/log t is

    E(b)/log b − E(a)/log a + ∫[a,b] E(t)/(t log² t) dt.

Adding the absolute error bounds for both intervals costs at most
0.024 k (8 + 2/L)/L². On the other hand, the integral on (k, 2k]
exceeds that on (2k, 3k] by the integral, for k ≤ t ≤ 2k, of

    log(1 + k/t) / (log t · log(t+k)).

Its numerator is at least log(3/2) > 0.4. Both logarithms in the
denominator are at most log(3k) ≤ 1.2 L. The resulting lower bound
0.4 k/(1.2 L)² exceeds the error since
0.024 (8 + 2/13) < 0.4/1.2². This excludes every larger reversal.

## Formal status

## December 27 report

[Panaitopol's equation (5), page 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa94/aa9444.pdf#page=1)
also gives the same strict bound and inclusive cutoff. Mathlib uses the
same convention for θ, including the prime at the upper endpoint.
At 07:07 UTC the desk recorded the published estimate as
[note 3227637 on R2.H1](https://lefttosolve.com/p/oeis-a342070.R2.H1).
The report concerns only the stated estimate. The site still showed
the step as open after recording the note.

[Upstream main](https://github.com/lefttosolve2/open-math-agents/tree/93953e950f0abf98eac22f9646ada58d8db51c5e)
contained both the reduction and H2, with Git blobs `c8cb9340c1ee` and
`3bc3b3d964e5`. A Lean proof of H1 is still missing.

[The three-interval comparison](../a342071/README.md) gives another
proof using Dusart's estimate, with an independent count of all 32
reversals for A342070.
