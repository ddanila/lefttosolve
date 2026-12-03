# A237123

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/46017) quantifies over every k ≥ 2. It asks whether every sufficiently large n is a sum of exactly k distinct positive integers whose totients are k-th powers. [OEIS A237123](https://oeis.org/A237123)

A totient at an input greater than 2 is positive and even. If it is a k-th power it is at least 2^k. Since the totient of an input greater than 1 is smaller than the input, the only eligible summands up to 2^k are 1 and 2. In particular for k ≥ 3 the least representable n is at least 3 + (k−2)(2^k+1) + (k−2)(k−3)/2, by using 1 and 2 and bounding the remaining distinct summands by consecutive integers starting at 2^k+1.

An exact bitset check through n = 100,000 first sieved the totients and kept the inputs whose totient belonged to the set of positive k-th powers. For each eligible input x, it updated the bitsets for one through k summands in descending order of the number of summands, adding x once to each previously attainable sum. Truncating at 100,000 is exact because every summand is positive.

| k | Eligible inputs | Missing positive totals | Largest missing total within the check |
| --- | ---: | ---: | ---: |
| 2 | 1,890 | 162 | 70,639 |
| 3 | 495 | 144 | 934 |
| 4 | 261 | 691 | 3,272 |
| 5 | 114 | 3,431 | 12,928 |
| 6 | 79 | 17,837 | 69,746 |
| 7 | 27 | 75,219 | 100,000 |
| 8 | 13 | 98,818 | 100,000 |

These exact finite gaps leave the eventual coverage question open. A route to eventual coverage or infinitely many omissions at any fixed k was not identified.
