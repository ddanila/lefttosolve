# A318988

[OEIS A318988](https://oeis.org/A318988) concerns equal totients. These two proofs classify the three-prime supports in separate branches of @AvPrince26’s reductions. They leave the larger supports open.

- With [three distinct primes on the right](../../proofs/oeis-a318988.R2.H3.R1.H3.R1.H1.R1.H1.lean), the only possible pairs are (14577, 29155) and (14787, 29575).
- With [three distinct primes on the left](../../proofs/oeis-a318988.R2.H3.R1.H3.R1.H2.R1.H1.lean), the only possible pair is (2275, 4551).

## Finite search

On the left branch write B = 35s and T = 24(s − 1). For a prefix of the primes on the right other than 3, let x be their product and t the product of their predecessors. Write M = 2Bt and N = 3Tx. The reduction gives N < M and bounds the next prime z by (mM + N)/(M − N) when m primes remain. At m = 1 the totient equation and the gap of one give (M − N)vz = Mv ± T, with v in {1, 3, 9, 27}.

At earlier stages, z − 1 divides Tu and every prime divisor of u divides B. The search verifies its upper bound is at most 2¹⁹. Stripping one shared prime at a time proves z − 1 divides T B¹⁹. Enumerate divisors of T extended by powers of 5, 7 and s. A small sieve can retain composites because only completeness matters. The stronger prefix test reserves a factor of two for each later prime.

## Checker budget

On December 26 the exploratory command `bash .oma/d26/lean .oma/d26/left/bench.lean` reached the 7 GiB limit and was killed. It tested primality throughout the divisor list. Using residue tests and sharing four fixed list sizes across prefixes brought the standalone Lean check of all cases down to 21 seconds and 1.2 GiB. All cases use kernel reduction.
