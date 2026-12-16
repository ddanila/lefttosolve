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
