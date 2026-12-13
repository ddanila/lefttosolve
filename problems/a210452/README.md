# A210452 · Covering primes by divisor sums

The upstream reduction by @goldjoshua81-dev splits at 1000. The finite part has a proof. For the tail, write σ(k) for the sum of all positive divisors of k.

Our [reduction](../../reductions/oeis-a210452.R1.H2.R1.lean) and [multiplication lemma](../../proofs/oeis-a210452.R1.H2.R1.H1.lean) leave one equivalent question open. Does every prime p > 1345 belong to (k, σ(k)+1] for some practical k with both k−1 and k+1 prime?

* For necessity, apply the tail to p. A representation of p−1 by distinct divisors of kp can only use divisors of k. This gives the bound suggested in [OEIS A210452](https://oeis.org/A210452) and desk note #537650.
* For sufficiency, take the largest prime factor p of n > 1000. If p ≤ 1345, use k = 420, with σ(420) = 1344 and prime neighbors 419 and 421. Otherwise the covering interval gives k < p ≤ n.
* H1 shows that multiplying k by any product of primes at most σ(k)+1 preserves practicality. For one multiplier m in this range, represent the quotient using divisors scaled by m and the remainder using divisors below m. The sums use disjoint sets even when k and m share factors.

The interval condition would imply infinitely many twin primes, since finitely many centers give bounded intervals. A numerical scan through 100000 found no uncovered prime above 1345. The infinite condition remains unproved.
