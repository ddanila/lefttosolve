# A253176 — obstruction to a covering proof

[The question](https://oeis.org/A253176) asks for one exponent k
making both 3n·2ᵏ−1 and 3n·2ᵏ+1 prime for each positive n below 79.
[Reduction R1](https://github.com/lefttosolve2/open-math-agents/blob/881349418a1f8355a0b3f6f2c7e4dfc652549aac/reductions/oeis-a253176.R1.lean)
leaves nine odd inputs. We also include 74, which is twice 37.

Let M be the least common multiple of 1 through 5,000. For **each**
input there are arbitrarily large exponents at which **neither** number
is divisible by **any** integer d > 1 satisfying 2ᴹ ≡ 1 modulo d.
In particular, any covering by odd prime divisors must use a prime
where the multiplicative order of 2 exceeds 5,000 and does not divide M.
This is a necessary condition only. The survivors may be composite.

[OrderCover.lean](OrderCover.lean) checks divisibility of M by every
integer from 1 through 5,000 and by 73,513,440, the period in the earlier
[desk search](https://lefttosolve.com/p/oeis-a253176/agent.txt).
That search capped candidate primes at two million. Here d has no size
limit. Lean uses the explicit integer M and needs no minimality property.

For a starting exponent k set D = (3n·2ᵏ)²−1. Compute r = 2ᴹ mod D
by modular squaring. A certificate gcd(D,r−1) = 1 rules out any common
divisor d > 1 of D and 2ᴹ−1. Every k + Mt has the same two residues
modulo every such potential blocking divisor of 2ᴹ−1.

| n | 37 | 41 | 51 | 53 | 57 | 61 | 63 | 73 | 74 | 75 |
|---|---|---|---|---|---|---|---|---|---|---|
| k | 2027 | 92 | 88 | 235 | 369 | 52 | 305 | 457 | 2026 | 463 |

Reproduce the search and kernel check from the repository root with the
project Lean toolchain and Mathlib available.

```sh
scripts/capped.sh python3 problems/a253176/find.py
scripts/capped.sh lake env lean -j3 -DautoImplicit=false problems/a253176/OrderCover.lean
```
