# A400939

The [OEIS entry](https://oeis.org/A400939) asks whether the walk with division by k eventually uses only additions for every k that is not a power of two. The related [A400940 reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/152788) concerns the halving walk.

Write T(n)=n(n+1)/2. If a tail uses only additions then a(n)=T(n)+c for a fixed integer c. If −c is absent from the triangular residues modulo k, this tail indeed cannot divide. The converse also holds despite the rule that a quotient must be new.

Suppose T(n)+c is divisible by k on some residue class modulo 2k, and suppose there are no more divisions. For each sufficiently large n in that class, the quotient tends to infinity and so cannot lie in the finite prefix. It must equal T(j)+c for an earlier index j on the tail. Hence
`(2n+1)^2−k(2j+1)^2=(k−1)(8c−1)`.
If k is a square greater than one, the left side factors into two integers, the sum factor growing without bound. The fixed right side is nonzero, so there are only finitely many solutions. If k is nonsquare, solving for j gives j=n/√k+(1/√k−1)/2+O(1/n). The differences j(n+2k)−j(n) would be integers converging to the noninteger 2√k. Both cases contradict the assumed tail.

Exact simulation through index 200,000 found a missing triangular residue after the last division for k=3, 5, 6, 7, 9, 10, 12, 24, and 63, at indices 4, 28, 14, 8, 9, 16, 26, 16, and 63 respectively. For k=2, 4, 8, 16, and 32, divisions continued through at least index 199,999. The remaining uniform question is whether every non-power-of-two walk reaches a missing residue.
