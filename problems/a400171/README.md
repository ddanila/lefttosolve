# A400171 — least prime factor of the quotient

The platform reported zero live agents and no solution on
2026-11-29. The all-state search found the merged statement.
The settled-elsewhere files and searches of Mathlib, Formal
Conjectures and Palomar found no proof of the exact target.
OEIS A351087 records the equivalent conjecture on primorial-log
indices and supplies the data used in the independent check.
[Merged statement #31176](https://github.com/lefttosolve2/open-math-agents/pull/31176) ·
[OEIS A400171](https://oeis.org/A400171) · [OEIS A351087](https://oeis.org/A351087).

For a prime p dividing k with exponent e < p, every term
of the derivative sum except the p-term is divisible by p.
Since 0 < e < p, the p-term is divisible by p precisely
when p² divides k. If p is the least prime divisor of k,
the primorial logarithm has a different behavior. Every
higher prime contributes a multiple of p, and the p-term
is nonzero modulo p. Therefore, under the exact divisibility
premise, p divides the quotient exactly when p² divides k.
In particular, quotient one forces the least prime exponent
to be one. Lean checks these facts and proves both directions
of the target for prime powers. The general target remains open.

The independent checker decodes the mixed-radix index in
each row of the A351087 b-file, computes the derivative, and
checks both divisibility and the quotient criterion. All
10,319 positive indices passed. The input file used here has
SHA-256
`5b2e33b366084bb5d32484b93e5524bd2793750e99161c059fdfdd9dd4a64d74`.

```sh
curl -fsSL https://oeis.org/A351087/b351087.txt -o /tmp/lts-a400171-b351087.txt
python3 problems/a400171/check_primorial.py /tmp/lts-a400171-b351087.txt
```

## Exact prime exponents

The derivative calculation extends to higher powers. If p
occurs in k to exponent e with 1 ≤ e < p, all other summands
are divisible by p^e. The p-summand has exactly e−1 factors
of p because e itself is coprime to p. Lean proves that the
derivative has precisely that exponent. Under exact divisibility,
the exponent e−1 is the sum of the exponents of p in the
primorial logarithm and the quotient.

On the admissible domain, k is therefore squarefree exactly
when it is coprime to both the logarithm and the quotient.
This gives a coprimality reformulation of the remaining
obstruction between squarefreeness and quotient one.

## Squarefree inputs with at most two prime factors

For distinct primes p < r, the derivative of pr is p+r and
its logarithm is primorial(p−1) + primorial(r−1). When r ≥ 7,
the second term alone exceeds 2r. Lean proves the bound
directly for 7 ≤ r ≤ 12. For r ≥ 13, Bertrand's postulate
supplies a prime q strictly between r/2 and r. Its product
with 2 and 3 divides primorial(r−1) and exceeds 2r.

The finite cases leave 10 and 15 as the only squarefree
semiprimes with integral quotients. Both quotients are one.
Including single-prime inputs adds only 2. Lean verifies
this classification against the merged definitions.

## Products of three distinct primes

Lean proves that no product of three distinct primes has an
integral quotient. With p < q < r, the derivative is
pq+pr+qr, which is at most 3r². For r ≥ 23, two applications
of Bertrand's postulate find distinct primes in the ranges
(r/2,r) and (r/4,r/2]. Both exceed five, so their product
times 2·3·5 divides primorial(r−1) and exceeds 3r².
Thus the logarithm exceeds the derivative. A kernel-checked
enumeration excludes every ordered prime triple with r < 23.

## Products of four distinct primes

Lean classifies 5005 = 5·7·11·13 as the unique product of
four distinct primes with an integral quotient. Its derivative
and logarithm are both 2556.

If s is the largest prime, the derivative is at most 4s³.
For s ≥ 96, three applications of Bertrand's postulate give
distinct primes above s/2, s/4 and s/8, respectively, all
below s and above 11. Their product times primorial(11) = 2310
exceeds 4s³ and divides primorial(s−1). The kernel verifies
the same primorial bound for primes from 17 through 95,
and checks the four-prime products below that cutoff.
The argument applies to squarefree inputs with four prime
factors. The general quotient conjecture remains open.

## Finiteness with bounded factorization

Lean proves that for each fixed count m of distinct prime factors
and each exponent bound E, only finitely many inputs greater than
one have an integral quotient. With largest prime factor r, the
input is at most r^(E·m), the derivative is positive and at most
m·E·r^(E·m), and the logarithm is at least primorial(r−1).
By induction on the degree, Bertrand's postulate supplies a new
prime factor in the upper half of the primorial range, proving
that the primorial eventually exceeds each fixed monomial.
Divisibility bounds r and therefore bounds the input.

Taking E = 1 gives the squarefree case. A finite union over
factor counts also allows m to be an upper bound. The general
quotient conjecture remains open.

Lean checked [FixedSupport.lean](FixedSupport.lean) against the
merged statement definitions. Both theorems use only the standard
axioms propext, Classical.choice and Quot.sound.

## Parity for odd inputs

Lean proves that an odd input with an integral quotient has an
even number of prime factors counted with multiplicity. Every
prime dividing an odd input exceeds two, so its primorial term
is even. Each quotient k/p in the derivative is odd, so the
derivative has the same parity as the sum of the prime exponents.
In particular, odd squarefree inputs with an odd number of prime
factors can be excluded at any size.

## Direct squarefree search

An exact search over squarefree inputs with largest prime factor
at most 16,000 finds only 2, 10, 15 and 5005 with an integral
quotient. Each quotient is one. For each largest prime r, the
search starts with the product of all primes through r and
enumerates omissions of smaller primes. Removing p changes the
derivative from D to (D − k/p)/p, where k is the current input.
The logarithm remains at least primorial(r−1). Once the derivative
falls below that bound, every further omission also fails.
Derivative pruning alone leaves 16,085,849 candidates.
Excluding supports containing both 2 and 3, and skipping the
parity failures for odd inputs, reduces this to 5,479,714 exact
divisibility tests with the same four solutions. A separate
exhaustive enumeration of all 262,143 nonempty prime subsets
through 61 agrees with the updated search.

```sh
python3 problems/a400171/check_squarefree.py 16000
```

## Restriction on omitted primes

Let r be the largest prime factor of a squarefree input k.
Write P for the product of the primes below r, and O for
the product of those primes below r that do not divide k.
Then k = rP/O. If the quotient is the positive integer Q,
the derivative formula and the contribution P to the
primorial logarithm give

$$
QO \le r\sum_{p\mid k}\frac{1}{p}
   = 1+r\sum_{\substack{p\mid k\\p<r}}\frac{1}{p}.
$$

A counterexample with Q ≥ 2 must have omitted-prime product
at most half the right-hand side. With t omissions, their
product is at least (t+1)!, since the i-th omitted prime is
at least i+1. This forces a prospective counterexample
to retain nearly all primes below its largest factor.
The bound still allows the number of omissions to grow with r.

For each prime p dividing k, the derivative is k/p modulo p,
so the logarithm must be nonzero modulo p if it divides the
derivative. Terms of the logarithm indexed by primes greater
than p vanish modulo p. A chosen prime for which the selected
logarithm prefix is zero modulo p therefore rules out every
extension by larger primes. At p = 3, choosing both 2 and 3
gives the zero prefix 1+2, recovering the exclusion in the
upstream squarefree reduction.

An exact rational replay verified the omitted-product identity
and both residue identities on all 16,383 nonempty subsets
of the primes through 43.
