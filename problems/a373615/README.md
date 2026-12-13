# A373615 and large prime cofactors

[The question](https://oeis.org/A373615) asks whether 105712 is the last
exception to representation as a practical number plus P(k) = k(9k−7)/2.
The following necessary condition for an exception is a hand proof.
It uses the smooth moduli from @ilpoli's [desk note #2386221](https://lefttosolve.com/p/oeis-a373615.R1.H2)
and the prime-chain criterion in [R1](https://github.com/lefttosolve2/open-math-agents/blob/44ae7dae4a/reductions/oeis-a373615.R1.lean).

## A prime test at each scale

Let M = 2^a 3^b with a ≥ 1 and b ≥ 0. Write σ for the sum of divisors.
Suppose σ(M) ≥ 25 and

    18 M² ≤ n ≤ 25 M σ(M).

Take the two indices k in [0,2M) with P(k) ≡ n mod M. There is one of
each parity. Indeed, P(2u) = 18u² − 7u and P(2u+1) = 18u² + 11u + 1
each permute residues modulo M. The difference at u,v is u−v times
a factor coprime to 6. Both remainders n−P(k) are positive.

Write n−P(k) = M d q, with d the full 2,3-smooth part of the quotient
and gcd(q,6) = 1. **Every exception requires d ≤ 4 and q prime with
q > σ(Md)+1 for both indices.**

To see this, start a prime chain for Md with all the twos, then all the
threes. Appending a prime p to a product C is allowed when p ≤ σ(C)+1.
Also σ(Ct) ≥ t σ(C), since multiplying the divisors of C by t gives
distinct divisors of Ct. Hence any remaining factor at most σ(C)+1
can be appended one prime at a time, including the empty list for 1.

Now q ≤ 25 σ(M)/d. If d ≥ 5 this is at most σ(Md). If q is composite
its least prime factor p satisfies

    5 ≤ p ≤ √q ≤ √(25 σ(M)) ≤ σ(M).

Append p first. Then q/p ≤ 5 σ(M)/d ≤ σ(Mdp). This also completes
the chain. Thus only the stated prime case can survive.

## How many distinct primes are forced?

For each b ≥ 3 with 72 (16 · 3^b)² < n, take the least a ≥ 0 for
which 72 M² ≥ n. Then a ≥ 5, 18 M² < n, and

    σ(M)/M ≥ (2−1/32)(3/2−1/54) = 35/12 > 72/25.

Consequently the test applies. Every forced prime lies strictly between
√n/3 and 9√n, by q > σ(M) and q ≤ n/M.

If B values of b qualify, there are 2B index choices with multiplicity.
A fixed k can appear at most twice, since the exponent of 3 in n−P(k)
is either b or b+1. A fixed prime q has at most two roots of P(k) ≡ n
mod q, since q > 3. Each residue has at most two representatives in
[0,√(2n/9)), an interval shorter than 2q containing all chosen indices.
Thus at least ⌈B/4⌉ distinct large primes are required. This grows
logarithmically with n. The argument does not rule out simultaneous
primality.

## Endpoint check

At n = 105712 the first test gives the following values. Each triple is
(k, d, q).

| M | σ(M) | Even k | Odd k |
|---|---|---|---|
| 48 | 124 | (64, 1, 1823) | (79, 3, 541) |
| 54 | 120 | (88, 2, 659) | (7, 2, 977) |
| 64 | 127 | (96, 1, 1009) | (47, 1, 1499) |
| 72 | 195 | (16, 1, 1453) | (79, 2, 541) |

The two rows using k = 79 illustrate why counting indices with multiplicity
would overcount the primes.
