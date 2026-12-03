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

## Twice a prime

For a prime p≥5, set k=2p. The walk makes exactly one division in either of these cases.

- p≡1 modulo 4 and 3 is a nonsquare modulo p.
- p≡3 modulo 4 and 7 is a nonsquare modulo p.

Before division, the values are T(n). Divisibility by 2p means n≡0 or −1 modulo 4 and n≡0 or −1 modulo p. This gives the first two candidate indices n of the term being divided, with the actual division taking place one step later.

| p modulo 4 | Candidate indices n | First and second quotients | Offset c modulo p after either division |
| --- | --- | --- | --- |
| 1 | p−1, 3p | (p−1)/4, 3(3p+1)/4 | −1/4 |
| 3 | p, 3p−1 | (p+1)/4, 3(3p−1)/4 | −3/4 |

Let the first quotient be u. If it is already visited, it is T(j) for some j, since all previous terms are triangular. In the first row the second quotient is 9u+3. If this were T(l), then (2l+1)² would exceed [3(2j+1)]² by 16. Here j≥1, so even the next odd square exceeds it by at least 40. In the second row the second quotient is 9u−3, and its putative odd square would fall short of [3(2j+1)]² by 32. Since p>3, a triangular first quotient has j≥2. The preceding odd square is at least 56 below. Thus the second quotient is new in both rows and one of the first two divisions succeeds.

The offsets are found by subtracting T(n+1) from the quotient. A further division would require T(i)+c≡0 modulo p, hence (2i+1)²≡1−8c modulo p. The right side is 3 or 7 in the first or second row, respectively, and is a nonsquare by hypothesis. This proves that the first successful division is the last.

Exact simulation for all primes p≥5 below 1,000 satisfying either hypothesis checked 88 cases. Nine of them skipped the first candidate and divided at the second.

## Higher powers of two times a prime

The same argument works uniformly for k=Lp/2 with L a power of two at least 4 and p an odd prime congruent to ε modulo L, where ε is 1 or −1. Put t=L−1 and u=(p−ε)/L. Then the first quotient is u and the second is t²u+εt. For ε=1 the two candidate indices of the term being divided are p−1 and tp. For ε=−1 they are p and tp−1. This follows by merging the classes n≡0,−1 modulo L with n≡0,−1 modulo p. After either division the offset modulo p is −1/L for ε=1 and 1/L−1 for ε=−1.

Define Δ=8εt+1−t². If u is triangular then t√(8u+1) is an odd integer. The number 8(t²u+εt)+1 differs from its square by Δ. The difference is nonzero, since t is odd and t²−1−8εt cannot vanish for an integer t. If 4t√(8u+1)−4>|Δ|, this number lies strictly between that square and one of its neighboring odd squares. The second quotient is therefore new if the first was visited. For fixed L the size inequality holds for all sufficiently large p.

Thus the walk makes exactly one division under this size inequality if 1+8/L is a nonsquare modulo p for ε=1, or 9−8/L is a nonsquare for ε=−1. These are exactly the values of 1−8c in the necessary triangular congruence for a later division. Exact simulation for p below 5,000 checked 82 qualifying primes at L=16 and 39 at L=32, including 15 cases where the first candidate was already visited.
