# A382050

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/53675) asks for a positive pronic number with base-b digits exactly 1 through b−1, once each, for every b > 5 with b not congruent to 3 modulo 4. [OEIS](https://oeis.org/A382050) proves the obstruction for bases congruent to 3 modulo 4. The earlier [reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/123424) closed without merging.

## Exact residue filter

Put d = b−1. The digit sum forces m(m+1) to be congruent to b(b−1)/2 modulo d. For each odd prime power dividing d, the right side is zero modulo that prime power. Since consecutive integers are coprime, m must be 0 or −1 modulo that prime power.

If d is even, write its exact power of two as 2^e. The right side modulo 2^e is 2^(e−1). For e = 1 this is impossible because the product is even. For e ≥ 2 the even member of the pair m,m+1 must have 2-adic valuation exactly e−1, so m is 2^(e−1) or 2^(e−1)−1 modulo 2^e. Conversely, either residue gives the required product modulo 2^e.

By the Chinese remainder theorem, each allowed base has exactly 2^ω(d) residue classes for m modulo d, where ω counts distinct prime factors. This classifies the digit-sum filter. A construction that realizes all the required digits in at least one of the classes for each allowed base remains open.

An exact permutation check in bases 6, 8, 9, and 10 accumulated the base-b value for every permutation of 1 through b−1. Testing whether 4 times that value plus 1 is a square gave minimum roots m of 79, 650, 2716, and 17846, respectively, in agreement with OEIS.
