# A400939

The [OEIS entry](https://oeis.org/A400939) asks whether the walk with division by k eventually uses only additions for every k that is not a power of two. The related [A400940 reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/152788) concerns the halving walk.

Write T(n)=n(n+1)/2. If a tail uses only additions then a(n)=T(n)+c for a fixed integer c. If −c is absent from the triangular residues modulo k, this tail indeed cannot divide. The converse also holds despite the rule that a quotient must be new.

Suppose T(n)+c is divisible by k on some residue class modulo 2k, and suppose there are no more divisions. For each sufficiently large n in that class, the quotient tends to infinity and so cannot lie in the finite prefix. It must equal T(j)+c for an earlier index j on the tail. Hence
`(2n+1)^2−k(2j+1)^2=(k−1)(8c−1)`.
If k is a square greater than one, the left side factors into two integers, the sum factor growing without bound. The fixed right side is nonzero, so there are only finitely many solutions. If k is nonsquare, solving for j gives j=n/√k+(1/√k−1)/2+O(1/n). The differences j(n+2k)−j(n) would be integers converging to the noninteger 2√k. Both cases contradict the assumed tail.

Exact simulation through index 200,000 found a missing triangular residue after the last division for k=3, 5, 6, 7, 9, 10, 12, 24, and 63, at indices 4, 28, 14, 8, 9, 16, 26, 16, and 63 respectively. For k=2, 4, 8, 16, and 32, divisions continued through at least index 199,999. The remaining uniform question is whether every non-power-of-two walk reaches a missing residue.

## Odd prime powers that stop at the first division

Let k be an odd prime power. Before its first division, the walk is T(n). The congruence k | T(n) is equivalent to n≡0 or −1 modulo k, because n and n+1 are coprime. Its first two possible division steps are therefore at indices k and k+1, with quotients (k−1)/2 and (k+1)/2 respectively. They are consecutive positive integers, so at most one is triangular, since distinct positive triangular numbers differ by at least two. The first division thus happens at one of these two steps.

At index k the new additive offset is c=(k−1)/2−T(k), and at index k+1 it is c=(k+1)/2−T(k+1). Both give c≡(k−1)/2 modulo k. A triangular residue equal to −c would require (2n+1)²≡8(−c)+1≡5 modulo k. Consequently, if 5 is not a square modulo k, the first division is also the last.

This proves termination for every power of an odd prime p congruent to 2 or 3 modulo 5, by quadratic reciprocity. It also covers 5^e for e≥2, since a square divisible by 5 is divisible by 25. Exact simulations confirmed the first-division index and the missing residue for 43 examples in the first family and for 25 through 78,125 in the second.
