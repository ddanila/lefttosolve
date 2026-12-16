# A351497 and the first appearance of prime factors

[OEIS A351497](https://oeis.org/A351497) starts with 1, 2, 3. Each new
term is the smallest unused positive number sharing a factor with the
second largest earlier term and coprime to the largest. The conjecture
asks whether the sequence is a permutation of the positive integers.

[Factors.lean](Factors.lean) assumes the upstream `Valid` and the
pointwise greedy inequality `Greedy`. These assumptions hold together
for a lexicographically least sequence by `greedy_exists` in the
[pending R2 construction](https://github.com/mariebks/open-math-agents/blob/656b5941a2212f8fe7b151c51e3fdff699b6899b/reductions/oeis-a351497.R2.lean#L118-L246).
I checked the application separately against that revision. The local
file imports only statement blob `06e3fc0f601b`. Lean 4.33.1 reports
only propext, Classical.choice and Quot.sound for all three results.

## Arbitrarily late multiples

For every prime p and exponent e, `prime_power_multiples` gives a
multiple of p^e beyond any cutoff. Suppose there are no such multiples
after K. Pick t ≥ e with p^t larger than every term before K. This power
is unused forever.

If the running maximum is divisible by p, wait for the first larger
term. Such a term exists by injectivity. The old maximum becomes
second largest and the new maximum is coprime to it. Hence p^t is
eligible at the following step. Only finitely many distinct terms can
be at most p^t, so every sufficiently late maximum avoids p.

Choose N ≥ K past that point and B a power of p with exponent at least
e exceeding all terms before N. No multiple of B has been used. At
each subsequent step let q be a prime shared by the chosen term and
the second largest earlier term. Then qB is eligible. The chosen term
is q times an integer at most B. By induction q ≤ B because it divides
an earlier term, and every new prime factor is also at most B. All
terms are therefore bounded by B², contradicting injectivity.

## First appearances

- `first_multiple_shape` shows that the first multiple of p^e for
  e positive is either p^e or q·p^e for a different prime q dividing
  the second largest term. If the shared prime is p, the power alone
  is eligible. Otherwise q·p^e is eligible and divides the chosen term.
- `smaller_prime_earlier` shows that before a term divisible by a
  prime q, every prime p < q has appeared as a factor. At the first
  appearance of q after initialization, a shared prime r must differ
  from q. If p has never appeared, rp is eligible and smaller than rq.

These results concern factors. A multiple can enter below both leaders
and never influence either of them. The pending [R1](https://github.com/lefttosolve2/open-math-agents/pull/191792)
and [R2](https://github.com/lefttosolve2/open-math-agents/pull/259559)
ask for recurrence among the leaders. To advance, one needs a reason
that a prescribed prime cannot remain confined to lower terms, plus
control of coprimality with the maximum for composite candidates.
