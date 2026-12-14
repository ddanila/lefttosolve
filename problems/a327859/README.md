# A327859 and the second nonzero digit

[The conjecture](https://oeis.org/A327859) excludes divisibility for nonsquarefree inputs. [The merged first-digit argument](https://github.com/lefttosolve2/open-math-agents/pull/231065) already excludes a leading nonzero digit at the largest prime divisor. Our [second-digit argument](../../reductions/oeis-a327859.R1.H2.R2.H1.R1.lean) treats the branch with exactly one factor of 2.

Write D for the arithmetic derivative. The first digit is 1. Let q be the next nonzero digit's prime, d its digit and B the product of all primes below q. Then D = 1 + B(d + qt). Stripping those digits leaves the tail exponential starting immediately after q, tested against n divided by 2q^d.

Every repeated prime divides D. Thus no odd prime below q can repeat. If q itself repeats, d is the unique residue −1/B modulo q, and that many copies of q must divide n. This gives infinite exclusions independent of the later digits. For instance, if 3 is absent and 5 repeats, then q = 5, B = 6 and d = 4. All inputs in this branch with exactly two or three factors of 5 are excluded. Likewise if 3 and 5 are absent and 7 repeats then B = 30 and d = 3, excluding exactly two factors of 7.

The residuals separate a simple q (d = 1) from a repeated q. A later repeated prime can cancel earlier contributions modulo itself, so the first-digit proof cannot simply be iterated. The next question is whether the congruence modulo higher powers of q excludes every allowed tail.

## When the repeated prime is largest

[ZeroTail.lean](ZeroTail.lean) proves that a counterexample in the repeated branch with q < 241 has a prime factor strictly larger than q. This is uniform in n. It does not impose a smoothness bound or restrict the primes in the cofactor.

For a zero tail, D = 1 + Bd. Since q^d divides n, q^(d−1) divides D. For primes from 5 through 239, testing q ∣ D and even the weaker q^(min(d,4)−1) ∣ D leaves just two pairs. The case q = 3 is impossible since D ≥ n/2.

| q | d | D | Required equation with n = 2q²m |
| --- | --- | --- | --- |
| 17 | 2 | 60061 | 21m + 34D(m) = 3533 |
| 19 | 1 | 510511 | 23m + 38D(m) = 26869 |

The product rule gives these equations. Nonnegativity bounds m by 168 and 1168 respectively. Lean checks the surviving residue classes using a recursion on the least prime factor. A positive tail forces a prime divisor above q by the first nonzero remaining digit.

Locally verified with Lean 4.33.1 against the upstream statement. The axiom audit of `A327859.larger_factor` returned propext, Classical.choice and Quot.sound. A separate local type check applied it to the exact H2 of [#295393](https://github.com/lefttosolve2/open-math-agents/pull/295393). H2 remains open for q ≥ 241 or a larger prime factor. A new approach needs to handle positive tails without enumerating successive primes.
