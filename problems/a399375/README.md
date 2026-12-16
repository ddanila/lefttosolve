# A399375

[OEIS](https://oeis.org/A399375) asks whether only Mersenne primes give equality of the two least ancestors on odd inputs. [Upstream R1](https://github.com/lefttosolve2/open-math-agents/blob/4c198cdbc632447da154aee67943a6381138bfc0/reductions/oeis-a399375.R1.lean) reduces the remaining problem to two possible directions of prime shifting on nonsquare composites with a prescribed number of factors.

## Mixed perfect powers

Our [reduction](../../reductions/oeis-a399375.R1.H2.R2.lean) uses preservation and reflection of perfect powers under the prime shift. The inverse on shifted factors comes from the merged R1.H1 proof. Unlike the [single prime power case](https://github.com/lefttosolve2/open-math-agents/pull/220204), this applies to any base.

Suppose k = x^d and either orbit equality holds. The tree value is then a d-th power. The [binary recursion proof](../../proofs/oeis-a399375.R1.H2.R2.H1.lean) tracks a trailing run of a zeros. At a noninitial one the shifted part is odd, so d divides a. At the leading one, d divides a+1 instead. Modulo m dividing 2^d−1 the resulting test is

    2(x^d + 1) ≡ 3·2^r (mod m),   0 ≤ r < d.

The Lean certificates exclude every base for these exponents.

| d | 3 | 7 | 11 | 29 | 47 | 73 |
|---|---|---|---|---|---|---|
| m | 7 | 127 | 2047 | 2089 | 2351 | 439 |

The test leaves fifth powers open. For example, 7^5 is 5 modulo 31, so r = 2 works. The main obstacle remains excluding collisions with several distinct prime factors and no common exponent, such as products of two distinct primes. See the [earlier prime-index analysis](../../CANDIDATES-notes.md#a399375-r1h2-in-prime-index-coordinates).
