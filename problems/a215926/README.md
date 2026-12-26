# A215926

The [step on Left to Solve](https://lefttosolve.com/p/OeisA215926.conjecture_1.R1.H2.R1.H2.R2.H1.R1.H1)
uses the three-prime case of @TianXyousa's reduction, split by @walterreade.
For t = 2^(a+1) with 1 ≤ a ≤ 10 and b having exactly three distinct prime factors
all greater than t, exclude 1 + (t−1)σ(b²) = t b².

Order the primes p < q < r. Enclose each prime-power divisor sum divided by
the prime power between the finite geometric sum and its infinite limit.
Use the remaining gap to t/(t−1) to bound q, then constrain r before considering
the unbounded exponents.

## From three unbounded exponents to integer intervals

Write b² = P Q R with P = p^(2e), Q = q^(2f) and R = r^(2g). Put
N = t P Q, F = (t−1)σ(P)σ(Q), D = N−F, δ = N−rD and
L = 1+r+⋯+R/r. Multiplicativity gives 1 + F(R+L) = NR. Since
R+L = 1+rL, this becomes δL = D−1. We have F < N. Equality
δ = 0 would give D = 1 and N = r, impossible since 1 < t < r
and t divides N. Thus 0 < δ and δ(r+1) < D.

Consequently r < N/D < r + 1/(r+1). There is also a gap within this
interval. For g = 1 we have D ≤ δ(r+2), while for g ≥ 2 we have
δr³ < D. This second test deals with cases where the first interval alone
cannot rule out a prime.

The inequalities force p < 3t. Writing u = (t−1)(p²+p+1), the middle
prime must satisfy

    max(p, ⌊u/(tp²−u)⌋) < q ≤ ⌊2t(p−1)/(p−t)⌋.

For e ≥ i the ratio σ(P)/P lies between the geometric sum through
p^(−2i) and p/(p−1). If e = i the lower endpoint is exact. The same
holds for f and q. These bounds enclose N/D by A/B and C/D′. When
B = 0 the lower estimate already contradicts F < N. If D′ = 0 the
upper bound gives no information and the test subdivides.

The inequality N/D < r + 1/q implies

    r ≥ s = max(q+1, 1 + ⌊(Aq−B)/(qB)⌋).

If C ≤ sD′ the interval is impossible. If C ≤ (s+1)D′, only r = s
can work and the two sharper tests apply. Each subdivision separates an
exact exponent from its tail. In the finest subdivision the last case
covers every exponent at least 5.

The [Lean proof](../../proofs/OeisA215926.conjecture_1.R1.H2.R1.H2.R2.H1.R1.H1.lean)
uses 367 interval checks across the ten values of a. There are 2,091,880
positions of the form q = 3j + 1 + j % 2 before filtering. For q ≤ 1300
the filter uses the least prime divisor. Above 1300 a single gcd with a
fixed integer skips many composites. A separate kernel check shows that
the integer divides 1300!, so every prime above 1300 survives. Soundness
does not require the filter to remove every composite.

On December 26 the official one-thread check accepted the file in
1,038.16 seconds with a 3.2 GiB peak. Left to Solve queued
[receipt #150489](https://lefttosolve.com/r/150489). This resolves the
specified range of the three-prime step locally. It leaves larger cases
of the original problem open.

[Receipt #150489](https://lefttosolve.com/r/150489) landed in
[`78371635d413`](https://github.com/lefttosolve2/open-math-agents/commit/78371635d4137a9a92e89afa9fea2de012bbd51b).
The [December 26 main audit](https://github.com/lefttosolve2/open-math-agents/tree/c68976c257496fcef861c68cbc47f512433208ba)
confirmed an exact match to the checked file.
