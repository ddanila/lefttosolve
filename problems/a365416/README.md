# Prime powers that differ by two

The remaining A365416 step concerns positive prime powers p^a and q^b
with q^b = p^a+2, a ≥ 3 and b ≥ 2. The [Lean proof](ExponentCoprime.lean)
shows that a and b are coprime. A common divisor d ≥ 2 would express
the pair as u^d and v^d with v ≥ u+1 and u ≥ 2. The binomial inequality
gives (u+1)^d − u^d ≥ d u^(d−1) ≥ 4, a contradiction.

The branch where a is even also has an unconditional published
exclusion. In that branch x = p^(a/2) is odd and q^b = x²+2.
Coprimality makes b odd and hence at least three. Bennett and Siksek's
Theorem 1 for gap prime 2 and gap exponent 1 forces q = 3 and b = 3.
Then x² = 25, which gives p = 5 and a = 2, outside this branch.
The cited classification has not been formalized in this repository.
[Bennett and Siksek, Differences between perfect powers](https://msp.org/ant/2023/17-10/ant-v17-n10-p05-p.pdf)

The source conjecture still requires the other exponent cases.
[OEIS A365416](https://oeis.org/A365416)
