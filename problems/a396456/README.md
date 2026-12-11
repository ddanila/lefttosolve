# Prime-complete numbers sharing a next prime

The exact scan through 10^18 found 1,304,916 prime-complete numbers.
The only adjacent pairs sharing a next prime were the four already
listed in the sequence. No three numbers shared a next prime.
[OEIS A396456](https://oeis.org/A396456)

| First number | Second number | Shared next prime |
| ---: | ---: | ---: |
| 32 | 36 | 37 |
| 90 | 96 | 97 |
| 480 | 486 | 487 |
| 4,608 | 4,620 | 4,621 |

For a given initial segment of the primes, the generator multiplies
its primorial by every smooth number on those primes through the
remaining size bound. Unique factorization makes this exhaustive and
gives distinct results. The scan sorts the results and computes the
first prime greater than the smaller member of each adjacent pair.
It compares that prime to the larger member. The next-prime function
is nondecreasing, so any shared next prime among nonadjacent numbers
would also occur in a run of adjacent pairs.

The [C++ scanner](scan_prime_gaps.cpp) uses the twelve-prime-base
deterministic Miller–Rabin test in its 64-bit range. Bertrand's
postulate keeps every next-prime query within that range under the
chosen limit. A separate direct factorization and prime sieve through
100,000 matched the 350 prime-complete numbers and all four pairs.
[Forišek and Jančina](https://ceur-ws.org/Vol-1326/020-Forisek.pdf)

From the repository root, reproduce the run with:
```sh
c++ -std=c++20 -O3 problems/a396456/scan_prime_gaps.cpp -o .oma/a396456-scan
scripts/capped.sh .oma/a396456-scan
```

This extends the published bound of 10^12. The computation does
not settle the unbounded step and is external to Lean.

## Separation for fixed prime support

For every fixed finite set of primes S, only finitely many distinct
positive S-smooth integers share a next prime. Let x<y be such a pair
and let r be the size of the support. Write y/x as a product of the
primes in S to integer powers. Distinctness makes this product different
from 1, and every exponent has absolute value at most log₂ y.
Matveev's theorem gives the following lower bound with C depending on S.
```text
(y−x)/x > exp(−C(1 + log(r log₂ y))).
```
For large y, Baker–Harman–Pintz supplies a prime in
[y−y^0.525,y]. Since a shared next prime excludes every prime in
(x,y], we must have y−x ≤ y^0.525. Then x ≥ y/2 for large y, and
the Matveev bound gives a constant multiple of y/(log y)^C as a
lower bound on y−x. The lower bound eventually exceeds y^0.525.
[Matveev's theorem](https://www.mathnet.ru/links/11696330cc866d273c92c771a63da235/im314_eng.pdf)
· [Baker–Harman–Pintz](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf)

For prime-complete numbers, the same comparison gives a quantitative
restriction on a hypothetical large collision. Take r to be the
larger support size, so the union is the first r primes. In Matveev's
general multiplicative bound the coefficient C can be taken to be
3·30^(r+4)·(r+1)^5.5 times the product of the logarithms of those
primes. Bertrand's postulate gives log pᵢ ≤ i log 2 for the i-th prime,
so log C = O(r log(r+1)). Also r ≤ log₂ y. Comparing the logarithms
of the upper and lower gap bounds now gives log y ≤ O(C log log y).
Taking another logarithm yields r log(r+1) ≥ c log log y for some
absolute c>0 and sufficiently large y. This still permits supports
that grow with y.

[GapComparison.lean](GapComparison.lean) checks the fixed-exponent
asymptotic comparison in Lean. The imported arithmetic estimates
above are cited in the prose proof, and the full argument has not
been connected to the platform statement in Lean.
