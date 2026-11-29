# A400940 — halving Recamán walk

The platform reported zero live agents and no solution on
2026-11-29. The all-state PR search found only the merged
statement. The settled-elsewhere files and the Mathlib,
Formal Conjectures and Palomar searches found no proof of
surjectivity. The source publishes the odd-chain equivalence
formalized here.
[Merged statement #47245](https://github.com/lefttosolve2/open-math-agents/pull/47245) ·
[OEIS A400939](https://oeis.org/A400939) ·
[OEIS A400940](https://oeis.org/A400940).

Lean proves that visiting 2m forces a visit to m by the next
transition. If m is already in the history, the conclusion
has already been met. Otherwise the halving rule takes it
as the next position. Iterating the implication gives the
corresponding closure down each odd dyadic chain.

Every fixed value appears only finitely often. Once a value
has occurred, a halving step cannot produce it again, and
after the transition index exceeds the value, an addition
cannot produce it either. Hence the walk eventually stays
above every fixed bound. Infinitely many visits to an odd
dyadic chain then force visits to arbitrarily high levels of
that chain and, by halving closure, to all lower levels.
The converse follows because a surjective walk must visit
every level of every chain. Lean checks the exact equivalence
and the escape lemma against the merged statement using only
the standard axioms. The infinite-visit condition remains open.

Run `python3 problems/a400940/check_holdouts.py` for an exact
million-term simulation. It reproduces the first four listed
first-occurrence records and leaves 51 as the least missing
positive integer at that cutoff.

## Both branches occur infinitely often

An all-halving tail would stay bounded, contradicting the
escape lemma. An all-addition tail would have the exact form
2·position(k) = k(k+3) + constant. Arbitrarily far into
such a tail, there are adjacent even positions at transition
indices 2u and 2u+1. Their halves differ by u+1, and both
halves must already have appeared because otherwise the
walk would halve. For large u the first half is above every
position before the tail and above position(u). Its earlier
occurrence must therefore have index j > u. The second half
must occur later than j, but the next addition already
increases the position by j+2 > u+1, a contradiction.

Lean checks both infinitude statements against the exact
platform recurrence. They do not decide whether every odd
dyadic chain is visited infinitely often.
