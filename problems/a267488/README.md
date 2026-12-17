# A267488 and small representatives of roots of unity

[OEIS A267488](https://oeis.org/A267488) asks whether the least admissible
base is 3ⁿ − 1 for every n ≥ 4. The [Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/e27871aeca482641340faad53f5e9351e5daff9e/statements/oeis-a267488.lean)
also asks for asymptotic equivalence, which would follow by dividing the
proposed equality by 3ⁿ.

## Restricting a counterexample

At p = 3 the congruence is 3ⁿ ∣ (b − 1)(b + 1). Only one factor
can be divisible by 3. Thus 3ⁿ − 1 is admissible and minimal for p = 3.

Suppose p ≥ 5 gives a smaller base. Let d be the order of b modulo p.
In the cyclotomic factorization of b^(p−1) − 1, only Φ_d(b) can
be divisible by p. Indeed, b is a root of X^d − 1 modulo p and cannot
be a root for any proper divisor of d. The polynomial X^(p−1) − 1 has
no repeated roots modulo p, so no other factor can contribute.
Taking absolute values in the product over primitive complex roots gives

    pⁿ ≤ |Φ_d(b)| ≤ (b + 1)^φ(d) < 3^(n φ(d)).

Consequently any challenger requires p < 3^φ(d). This excludes orders
1 and 2, and restricts orders 3, 4 and 6 to p = 5 or 7. The estimate
leaves unbounded orders.

## Exact finite search

Run `scripts/capped.sh python3 problems/a267488/lifts.py`. For each odd
prime 5 ≤ p ≤ 2000, start with a primitive root g modulo p and raise
it to the pth power at each lift. If r^(p−1) is 1 modulo p^k, then
(r^p)^(p−1) is 1 modulo p^(k+1) by the binomial theorem. The residue
modulo p remains g. Its powers therefore give p−1 distinct solutions,
exhausting the simple roots by unique lifting.

The loop considers both signs of each representative. When the smaller
one is ≤ p the other is admissible and precedes any translate by pⁿ.
Across 13,422,084 pairs for 4 ≤ n ≤ 100, p = 5 always gives the
smallest base among the tested primes, strictly above 3ⁿ − 1.
For example at n = 6 this minimum is 1068 versus 728. For n ≤ 6
the scan covers every possible challenger since p < b. At n ≥ 7
the range 2000 < p < 3ⁿ − 1 is untested, and the computation gives
no bound for n > 100. This check is outside Lean.
