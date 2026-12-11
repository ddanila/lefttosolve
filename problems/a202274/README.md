# A202274 congruence restrictions

Suppose \(p\) is an odd prime, \(k>0\), and
\(\sigma(p^{2k})=2^m-1\). Pairing the geometric sum gives
\[
  2^{m-1}=1+p\frac{p+1}{2}\sum_{j=0}^{k-1}p^{2j}.
\]
The undivided sum shows \(m\ge4\). Since \(p^2\equiv1\bmod8\),
the sum on the right is \(k\bmod8\). Reducing the identity
gives exactly four possible residue pairs.

| \(p\bmod16\) | \(k\bmod8\) |
| ---: | ---: |
| 1 | 7 |
| 5 | 1 |
| 9 | 3 |
| 13 | 5 |

Every divisor \(d\) of \(p(p+1)/2\) must also satisfy
\(2^{m-1}\equiv1\bmod d\), so the order of 2 modulo \(d\)
divides \(m-1\). If \(m\) is even, 2 is a square modulo
every such \(d\), by doubling the congruence. Applying
the supplementary law for the Jacobi symbol to \(p\)
and \((p+1)/2\) leaves only the first row.

[Congruences.lean](Congruences.lean) checks the table,
the order restriction, and the even-exponent conclusion.
These are necessary conditions. The remaining exclusion
is a base-2 case of the Goormaghtigh equation.
[OEIS A202274](https://oeis.org/A202274)
· [No New Goormaghtigh Primes](https://math.colgate.edu/~integers/y98/y98.pdf)


## Prime binary exponents

If m is prime, every prime divisor r of 2^m−1 has order m for 2
modulo r, so r is 1 modulo m. Therefore every divisor of 2^m−1
is also 1 modulo m. A geometric sum with length d dividing 2k+1
divides σ(p^(2k)), so it is 1 modulo m in any solution.

Multiplying that congruence by p−1 gives p^d ≡ p modulo m.
If p differs from m, the order of p modulo m divides d−1 for each
positive divisor d of 2k+1. In particular, if 3 divides 2k+1, the
three-term sum forces m to divide p(p+1), hence m ≤ p+1.
These restrictions are checked in Congruences.lean.

If the prime exponent m exceeds the odd base p, then p is between
2 and m−2. Its order modulo m therefore exceeds 2. For any two
nontrivial divisors d and e of the length 2k+1, the preceding order
restriction gives gcd(d−1,e−1) > 2. In particular, a local length
divisible by 35 rules out every prime exponent m > p, since
gcd(5−1,7−1) = 2.

The largest term p^(2k) also gives m > bk whenever 2^b ≤ p².
Taking b = 3 gives m > 3k for every odd prime base. Since the full
length 2k+1 is then less than m for positive k, the geometric-sum
congruence rules out p ≡ 1 modulo a prime m. If p ≤ 3k and the
length is divisible by 3 or 35, the size bound and the preceding
order restrictions rule out every prime binary exponent.

## Divisibility at even binary indices

For a prime q with q−1 a power of two, q can divide a geometric
sum of odd length only if the base is 1 modulo q and the length
is divisible by q. Indeed the order divides both the odd length
and q−1, so it equals one. Applying this to primes 3, 5 and 17
in the Mersenne number gives the following checked restrictions.

| Binary exponent | Base | Length |
| --- | --- | --- |
| 2 divides m | p ≡ 1 modulo 3 | 3 divides 2k+1 |
| 4 divides m | p ≡ 1 modulo 240 | 15 divides 2k+1 |
| 8 divides m | p ≡ 1 modulo 4080 | 255 divides 2k+1 |

Lifting the exponent sharpens the length divisibilities to exact
valuations. For q = 3, 5, and 17, when 2, 4, and 8 respectively
divide the positive binary exponent m, Lean verifies
v_q(2k+1) = 1 + v_q(m). The extra factor comes from 2²−1,
2⁴−1, or 2⁸−1. Each initial Mersenne number is divisible
by its corresponding prime exactly once.

The five known Fermat primes give an exact converse. For q equal
to 3, 5, 17, 257, or 65537, their respective binary orders are
2, 4, 8, 16, and 32. In any solution, that order divides m if and
only if p is 1 modulo q and q divides 2k+1.

In particular, when 32 divides m, all five primes divide the
length, so 4,294,967,295 divides 2k+1. Together with the condition
modulo 16 on the base, this gives 68,719,476,720 dividing p−1.

For a solution with 32 dividing m, these divisibilities give
p ≥ 2^35 and k ≥ 2^31−1. The largest term then gives
m > 70k ≥ 2^37. Lean checks that this excludes m = 2^t for
5 ≤ t ≤ 37. The minimum index and the length condition when
4 divides m exclude the smaller powers of two.
