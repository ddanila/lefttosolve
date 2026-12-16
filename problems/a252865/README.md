# A252865 and new prime factors

[OEIS A252865](https://oeis.org/A252865) asks whether the adjacent prime terms starting at 2, 10, 38, 50 and 56 are the only ones.

## Two sufficient inequalities

Just before step n ≥ 58, let p be the least prime that has never divided a term, and q the least prime factor of a(n−2). Write x = a(n). The first 57 terms contain every prime through 53 as a term, and no larger prime factor.

The following two bounds would suffice.

1. For odd q, x < qp.
2. Whenever x = 2p, the least unused even squarefree number immediately after this step exceeds p.

Indeed, qp is always eligible. The factor q cannot divide the intervening term by adjacent coprimality, and p has never occurred. If x introduces any prime r, it also contains a factor of a(n−2), so qp ≤ qr ≤ x ≤ qp. This forces r = p and x = qp. The first bound now forces q = 2.

Two steps after 2p, the unused term p is eligible since the intervening term is coprime to 2p. Any smaller eligible value must be even. The second bound excludes all such values, so p occurs exactly two steps after its introduction. Consequently any pair of consecutive primes after the initial segment would require consecutive even introductions, contradicting adjacent coprimality. The pair straddling the boundary is also excluded since term 58 is 94.

## Finite evidence

The [replay](prime_pairs.cpp) checks the stronger inequalities 11x < 10qp for odd q and 10 times the least unused even squarefree number > 13p at introductions. It tests these by integer comparisons. Neither estimate has an unbounded proof. In particular, a smaller unused multiple can be temporarily excluded by a common factor with the intervening term.

From the repository root run

```sh
curl -fsSL https://oeis.org/A252865/b252865.txt -o .oma/a252865.txt
g++ -O3 -Wall -Wextra problems/a252865/prime_pairs.cpp -o .oma/a252865
scripts/capped.sh /usr/bin/time -v .oma/a252865 < .oma/a252865.txt
```

The [shared search](../greedy_multiples.hpp) marks multiples of prime squares unavailable and compares against a direct scan through step 5,000. It fails if no eligible value is found below the sieve limit. The run matched all 10,000 published rows. Through five million terms it found exactly the five listed pairs and checked 298,304 completed introductions from 59 onward. The largest observed odd-q ratio x/(qp) was about 0.905512 and the smallest even-hole ratio was about 1.32203. The run took 5.70 seconds and peaked at 1,220,784 KiB. This is external evidence only.
