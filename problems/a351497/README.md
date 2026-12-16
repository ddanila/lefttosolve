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

## Unbounded prime terms

`prime_term` shows that for every B ≥ 3 there is a **prime term**
larger than B by index D·D! + D, where D = B!. This strengthens the
factor result in a different direction. The bound is deliberately
large and the proof never evaluates the factorials.

Use the jumps described in @aukaukauk's notes and formalized in
[PR #259559](https://github.com/lefttosolve2/open-math-agents/pull/259559).
Let s < M be the leaders just before a jump. The incoming term x
is the smallest integer above s sharing a factor with s and coprime
to M. The new leaders are M and x in increasing order.

1. The leaders are coprime, initially and after each jump. Every M
   eventually becomes the lower leader, since s grows without bound.
   Every divisor d > 1 of s has already occurred by this jump.
   Otherwise d would be eligible and the chosen x could not exceed s.
2. Suppose every lower leader through value F+D has only prime factors
   ≤ B, where F = D·D!. Consider the first upper leader exceeding F.
   Immediately before this jump both leaders are ≤ F. All their prime
   factors divide D, including those of M since it later becomes a
   lower leader. Thus s+D shares a factor with s and is coprime to M.
   The new upper leader lies in (F,F+D].
3. Each F+a with 1 ≤ a ≤ D equals a·(D·(D!/a)+1). The second factor
   exceeds one and is 1 modulo every prime ≤ B. This contradicts the
   assumption when the new upper leader becomes the lower one.

Thus some lower leader s ≤ F+D has a prime divisor p > B. The jump
time is at most s+1 by distinctness, and p occurs strictly before it.
This proves unboundedness without establishing that each particular
prime occurs. The next issue is whether the leaders can skip a given
prime forever despite taking on arbitrarily large prime divisors.

### Checking the connection to the greedy construction

The local theorem uses the jump hypotheses explicitly. To check the
existential conclusion, concatenate the pinned R2 file (Git blob
`3244908a88d1b4c823669afa861de6c6b7adf611`), this directory's
`Factors.lean` without its import line, and the following Lean code.
This application passed Lean 4.33.1 with only the three standard
axioms. Neither open child of R2 is assumed.

```lean
open OMA.R_oeis_a351497_R2
theorem prime_demo : ∃ c : ℕ → ℕ, Valid c ∧ LexLeast c ∧
    ∀ B : ℕ, 3 ≤ B → let D := B.factorial
                     ∃ i ≤ D*D.factorial+D, (c i).Prime ∧ B < c i := by
  obtain ⟨c,hv,hl,hs,hm,hg⟩ := greedy_exists
  obtain ⟨s,M,x,t,ho,ht⟩ := jump_orbit hv hs hm hg
  have pair : A351497.Leaders s M x := by
    refine ⟨ho.1, ho.2.1, ?_, ?_, ?_, ?_, ?_, (increasing ho).2⟩
    · exact fun j => (ho.2.2 j).1
    · exact fun j => (ho.2.2 j).2.2.1
    · exact fun j => (ho.2.2 j).2.2.2.1
    · exact fun j => (ho.2.2 j).2.2.2.2.1
    · exact fun j => (ho.2.2 j).2.2.2.2.2
  exact ⟨c,hv,hl,A351497.prime_term hg pair ht⟩
#print axioms prime_demo
```

## Prime terms occur out of order

The [OEIS comment](https://oeis.org/A351497/internal) about primes
occurring in natural order fails for **terms**. The first-appearance
theorem above concerns **prime factors**. These are different events.

| One-based term index | Prime term | Second largest before selection | Largest before selection |
| ---: | ---: | ---: | ---: |
| 4,594,538 | 2,376,859 | 4,753,718 | 4,753,735 |
| 9,193,406 | 2,376,851 | 9,507,404 | 9,507,411 |

The smaller prime first becomes a term over four million positions
later. Both primes occur, so this example is compatible with the
permutation conjecture. It rules out deducing all prime terms from
unboundedness by assuming increasing order.

[prime_order.cpp](prime_order.cpp) verifies both numbers by trial
division and runs two calculations. This is a computational
counterexample to the ordering claim, outside the Lean statement.

1. Starting with (2,3) at jump zero, scan integers above the lower
   leader s until one shares a factor with s and is coprime to the
   upper leader M. This uses no table of used terms. Smaller choices
   do not change the leaders and every earlier term above s equals M,
   which is ineligible. A prime above 3 can first occur only when it
   divides s. It is then eligible since the leaders are coprime, and
   must occur before the next jump. The first divisible lower leaders
   for the two primes occur at jumps 2,181,785 and 4,363,562.
2. Replay every term using the original greedy rule. For each distinct
   prime p dividing s, search unused multiples of p coprime to M and
   take the minimum over these searches. A cursor for (p,d) passes
   only multiples already used or sharing a factor with d. It applies
   whenever d divides M. During one search the least common multiple
   of observed blockers always divides M. The replay also scans every
   smaller candidate directly through index 5,000 and checks the
   published value a(176478) = 42. A failed search below the allocation
   limit stops the program with an error.

Run from the repository root.

```sh
g++ -std=c++17 -pedantic -Wall -Wextra -Werror -O3 problems/a351497/prime_order.cpp -o /tmp/a351497-order
scripts/capped.sh /tmp/a351497-order
```
