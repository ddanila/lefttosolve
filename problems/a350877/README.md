# A350877

For the [Sisyphus sequence](https://oeis.org/A350877) write a(n) for the value after n transitions, so a(0)=1. In the [reduction](../../reductions/oeis-a350877.R1.lean) surjectivity implies that every positive m occurs arbitrarily late. Indeed, any occurrence of 2^N m leads after N halvings to m. The dyadic descent observation is also in desk note #497312.

## A quantitative return bound

The [window theorem](../../proofs/oeis-a350877.R1.H1.lean) gives

    (2^d a(n+d))² < n   implies   a(n) = 2^d a(n+d).

After k prime additions let p be the next unused prime. The quantity n+a(n) never increases under halving. Each addition increases it by at most p+1, so n+a(n) ≤ 1+k(p+1). Since k+2 ≤ p, an addition at time n must lead to a value whose square exceeds n. This forces the previous step at a small visit to have been a halving. Iteration proves the bound.

For odd a(n), a return to any value at most B within the next L steps therefore requires n ≤ (2^L B)². Conversely, if every odd m occurs arbitrarily late, taking an occurrence after (2^d m)²+d forces an earlier occurrence of 2^d m. This proves the equivalence. Establishing these arbitrarily late odd visits remains open.
