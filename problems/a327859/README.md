# A327859 and the second nonzero digit

[The conjecture](https://oeis.org/A327859) excludes divisibility for nonsquarefree inputs. [The merged first-digit argument](https://github.com/lefttosolve2/open-math-agents/pull/231065) already excludes a leading nonzero digit at the largest prime divisor. Our [second-digit argument](../../reductions/oeis-a327859.R1.H2.R2.H1.R1.lean) treats the branch with exactly one factor of 2.

Write D for the arithmetic derivative. The first digit is 1. Let q be the next nonzero digit's prime, d its digit and B the product of all primes below q. Then D = 1 + B(d + qt). Stripping those digits leaves the tail exponential starting immediately after q, tested against n divided by 2q^d.

Every repeated prime divides D. Thus no odd prime below q can repeat. If q itself repeats, d is the unique residue −1/B modulo q, and that many copies of q must divide n. This gives infinite exclusions independent of the later digits. For instance, if 3 is absent and 5 repeats, then q = 5, B = 6 and d = 4. All inputs in this branch with exactly two or three factors of 5 are excluded. Likewise if 3 and 5 are absent and 7 repeats then B = 30 and d = 3, excluding exactly two factors of 7.

The residuals separate a simple q (d = 1) from a repeated q. A later repeated prime can cancel earlier contributions modulo itself, so the first-digit proof cannot simply be iterated. The next question is whether the congruence modulo higher powers of q excludes every allowed tail.
