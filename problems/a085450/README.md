# A085450 and bounded witnesses

[OEIS A085450](https://oeis.org/A085450) asks for a witness m > 1 dividing the sum of the nth powers of the first m primes. [R1.H2](https://lefttosolve.com/p/oeis-a085450) asks for every n > 3. [PR #227546](https://github.com/lefttosolve2/open-math-agents/pull/227546) gives periodic families and leaves residual classes.

[Obstruction.lean](Obstruction.lean) proves that no finite list of fixed witnesses can cover the tail, even allowing arbitrary exponent classes for each witness.

* If a prime p divides m, then p ≤ m, so p occurs exactly once among the first m primes. If p − 1 divides n > 0, Fermat's theorem makes every other summand 1 modulo p. The sum is then m − 1 modulo p, contradicting divisibility by m.
* For every positive multiple of B!, any witness therefore has least prime factor greater than B + 1. In particular n = B! (N + 1) exceeds N and excludes every m from 2 through B + 1.

This leaves existence open. Any new approach must allow the prime factors of the witness to grow. The obstruction does not rule out a finite collection of formulas producing varying witnesses.

Verified locally with Lean 4.33.1 against upstream statement blob `115576a368f1f51d62d7c044bd688590d8191e67` as `OMAStatements.S_oeis_a085450`. The axiom check for `A085450.escape` lists only propext, Classical.choice and Quot.sound.
