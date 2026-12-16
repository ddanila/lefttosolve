# A303401 — a limit on modular counterexamples

[Sun's conjecture](https://oeis.org/A303401) asks for an equality with nonnegative indices. Write P(a) = a(3a−1)/2. The following local result allows arbitrary integer targets and even fixes one exponent in advance.

**Claim.** Given any integer n, nonnegative c and positive modulus M ≤ 10^96, there are nonnegative a, b, d with

    P(a) + P(b) + 3^c + 3^d ≡ n (mod M).

The argument also works for any M with at most five distinct primes p > 10^8 satisfying all three conditions below.

* p² divides M.
* p ≡ 3 mod 4.
* 3^(p−1) ≡ 1 mod p².

The bound uses the reproducible finite prime check below. This rules out a fixed congruence obstruction in this range. The witnesses can be much larger than n, so it leaves the exact equality open.

## Choosing the exponent

Put T(d) = 24(n−3^c−3^d)+2. Call a prime relevant if p > 3, p ≡ 3 mod 4 and p² divides M. Write r(p) for the order of 3 modulo p. For each such p, the condition p divides T(d) forbids at most one residue of d modulo r(p) if we want T(d) to be a unit. Call p exceptional if it also passes the third test above.

We first arrange that T(d) is a unit at every exceptional prime, and at selected smaller relevant primes. The following construction specifies residues of d at pairwise coprime prime powers. Whenever a condition has no forbidden residue we may discard it.

1. For 11 avoid its forbidden residue modulo 5. For 1006003 avoid the projection of its forbidden residue modulo 55889, a prime congruent to 1 modulo 4 dividing its order. Impose these only when relevant.
2. Start one chain at each of the at most five larger exceptional primes. At its current prime p, if r(p) has a prime divisor q ≥ 7, select the largest such q. Avoid the projection of the forbidden residue modulo q. If q itself is relevant and nonexceptional, continue the chain at q so that T(d) will be a unit there too. Otherwise stop. Chains decrease strictly since r(p) divides p−1. Shared nodes need only be processed once.
3. If r(p) has no prime divisor ≥ 7, stop the chain with a restriction modulo the odd part h of r(p). Avoid the projection of the forbidden residue modulo h. Here h has only factors 3 and 5. Since p ≡ 3 mod 4, r(p) is h or 2h. The case h = 1 is impossible since p would divide 8. For h = 3 the only possible p is 7, from 3^6−1 = 728. For h = 5 the only possible p is 11, from 3^10−1 = 2³·11²·61. The prime 11 already has its own condition.

These restrictions can all hold together. For each q ≥ 7 there are at most five forbidden residues from the chains, plus at most one for 1006003. For the restrictions supported on 3 and 5, count fractions of excluded classes modulo their least common multiple. There is at most one condition from 11 and at most five terminal conditions from the chains. At most one terminal condition has h = 3, and all other new ones have h ≥ 9. The union excludes at most

    1/5 + 1/3 + 4/9 = 44/45.

If no chain ends at 7 the bound is even smaller. Thus choose allowed residues on these prime powers and at each selected q. This guarantees the requested units regardless of the remaining choices.

## Lifting at the remaining primes

Process the remaining relevant primes p in increasing order. None is exceptional or has any digit of d modulo p prescribed. At this stage fix d modulo p−1 by extending the already assigned residues at smaller primes, using arbitrary digits as necessary. This works since every prime divisor of p−1 is smaller than p. Keep all previously assigned digits when extending.

If T(d) is nonzero modulo p, nothing more is needed. Otherwise, for p^e exactly dividing M, choose d modulo p^(e−1) so that T(d) vanishes modulo p^e. Indeed 3^(p−1) = 1 + pu with p not dividing u. By the binomial theorem,

    3^((p−1)p^(j−1)) ≡ 1 + p^j u (mod p^(j+1))    for j ≥ 1.

Starting at j = 1, adding a multiple of (p−1)p^(j−1) to the current exponent representative lets us cancel the next digit of T, since 24·3^d·u is a unit modulo p. This calculation determines only the new p-adic digit. Combine it with all other prescribed residues by the Chinese remainder theorem. Earlier prime conditions persist since their periods have no prime factors as large as p. Finally take a nonnegative representative d.

## Recovering the pentagonal numbers

At each prime power dividing M solve for a,b locally.

* At 2 and 3 set b = 0 and a = 2u. The polynomial P(2u) = 6u²−u is minus the identity modulo either prime and has unit derivative. Lifting one digit at a time gives every target residue.
* At p > 3 use 24P(a)+1 = (6a−1)². It suffices to write T(d) as a sum of two squares modulo p^e. Every residue modulo p is a sum of two squares since the set of squares and its translate reflected about the target each have (p+1)/2 elements. For a nonzero target one coordinate is a unit, so its double is a unit and the representation lifts one digit at a time. For a zero target modulo p with p ≡ 1 mod 4 use a square root of −1 and 1 to start the same lift. For p ≡ 3 mod 4 a zero target modulo p is already zero modulo p^e by construction, including e = 1. Use two zeros.

Combine the local indices by CRT, imposing the conditions on a modulo one extra factor of 2 at the even prime power to accommodate division by 2. Take nonnegative representatives. Finally, six distinct squared prime factors above 10^8 would force M > 10^96.

## Finite prime check

Run from the repository root with a compiler supporting unsigned 128-bit arithmetic.

```sh
g++ -O3 -Wall -Wextra problems/a303401/orders.cpp -o .oma/a303401-orders
scripts/capped.sh .oma/a303401-orders
```

The sieve tested 2,880,949 primes p ≡ 3 mod 4 with 3 < p ≤ 100,000,000. Only 11 and 1006003 passed the third test. Their orders are 5 and 1006002 respectively. The modular products fit in 128 bits since the moduli are at most 10^16. The search took 0.76 seconds and peaked at 16,012 KiB. This is a computationally assisted argument without a Lean certificate.
