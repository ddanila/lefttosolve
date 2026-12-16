# A025416

Let r(m) count unordered representations of m as four positive squares. For an attained count n, [A025416](https://oeis.org/A025416) gives the least m with r(m) = n. Perry asks whether this sequence keeps descending. The registered statement requires genuine adjacent descents, with both counts attained.

The [reduction](../../reductions/oeis-a025416.R1.lean) and [modular proof](../../proofs/oeis-a025416.R1.H1.lean) prove that r(m)/(m+1) is unbounded. The idea of using large counts to force descents or omissions appears in @wzwzwz9394’s desk note #2424132. Here the proof uses only finite counting and divergence of the reciprocal prime sum.

## Modular count

For each odd prime p the equation xy = zw has at least p³+p²−p solutions. For x nonzero choose z,w freely. For x zero choose y freely and require z or w zero. Choose a,b with a²+b² = −1 modulo p. The injective map

    (x,y,z,w) ↦ (x+y, z−w, a(x−y)−b(z+w), b(x−y)+a(z+w))

takes the determinant equation to a sum of four squares equal to zero. Chinese remaindering multiplies the counts. Relative to M³ the gain for a product M of odd primes is at least the product of 1+1/p−1/p². This exceeds any prescribed constant by divergence of the sum of prime reciprocals.

## Integer counts and descents

Lift each component to [M,2M). Squared norms are multiples of M at most 16M², so there are at most 16M+1 possibilities. Sorting loses a factor of at most 24. A gain above 7000C therefore gives an m with r(m) > C(m+1).

If every count from K onward occurs and no genuine descent occurs after L ≥ K, the least representatives strictly increase there. Thus n ≤ a(n)+L for every n ≥ L. Take C = L+1 and n = r(m) from the preceding paragraph. Then a(n) ≤ m and n > m+L, a contradiction.

Eventual attainment (H2) remains open. It is sufficient for the conjecture and may be stronger than necessary. Without it, the proved alternative is infinitely many genuine descents or infinitely many missing counts.
