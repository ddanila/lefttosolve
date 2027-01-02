module

public import ReflectedPrimes.Multiplicity
public import ReflectedPrimes.Dyadic

/-!
For \(p_i\) the ith prime, put \(S_n(k)=p_{n+k}+p_{n-k}\), with \(1\le k<n\).

* `Reflected.multiplicity` supplies at least m distinct values, each attained
  at least m times already on offsets k with km ≤ n, where
  m = ⌊exp(c √(log n))⌋ and c > 0.
* `Reflected.divergence` gives divergence of A269043 and all fixed multiplicities.
* `Reflected.collision` gives the eventual OEIS assertion.
* `Reflected.pair_growth` gives at least c' n √(log n) unordered equal pairs.

All four hold for every sufficiently large n, without an extra hypothesis.
-/

#print axioms Reflected.multiplicity
#print axioms Reflected.divergence
#print axioms Reflected.collision
#print axioms Reflected.pair_growth
