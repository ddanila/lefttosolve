# A401456

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/78837) asks whether the minimum distinguishing window length m for cyclic Legendre symbols, divided by log₂ p, tends to 2 along a density-one set of prime indices. [OEIS A401456](https://oeis.org/A401456) gives the counting lower bound p−m ≤ 2^m.

For an odd prime p, the length m is at most (p−1)/2. Fix any nonzero shift h. Over residues t, the sum of χ(t)χ(t+h) is −1. To see this, count the solutions of y²=t(t+h). Their number is p plus the character sum. The bijective change of variables u=2t+h−2y and v=2t+h+2y gives uv=h², so there are p−1 solutions. The two positions with a zero symbol contribute zero to the character sum and are mismatches. Of the remaining p−2 positions, exactly (p−3)/2 have matching symbols. An equal pair of windows of length (p−1)/2 would require more matches than that for their shift.

Exact cyclic windows for all 302 odd primes through 1,999 satisfy both bounds. At p=1,999 the shortest distinguishing window has length 21. The sample mean of m/log₂ p is approximately 1.98127. These bounds leave the asserted density-one limit open, since the total match count does not control how matches cluster into long consecutive runs.
