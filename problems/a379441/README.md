# A379441 and repeated prime factors

[The checked reduction](../../reductions/oeis-a379441.R2.lean) treats the
[greedy sequence](https://oeis.org/A379441) in which **the primes of the
previous term** constrain the next exponents. The propagation argument
comes from @ilpoli's [desk notes](https://lefttosolve.com/p/oeis-a379441)
starting at #2390656. The first-square and recurrent-move arguments use
that direction of the constraint.

If the first multiple of each odd prime square that appears is the
square itself, greed forces the consecutive terms p², p, 2p². A prime
p cannot occur earlier, since its predecessor must be divisible by p².
A recurring admissible move m also makes m q² admissible at the same
times for every prime q > m. If q divides the previous term then it has
exponent one there, so adding q² preserves the unit difference. Greed
eventually takes every recurring move, since the sequence uses each
smaller candidate at most once. Together these two observations give
arbitrarily large prime terms, enough for the permutation argument.

## A sharper informal criterion for the permutation alone

Write D(h) = h / rad(h), removing one copy of each prime. The permutation
property is equivalent to D(h) being bounded along some infinite
subsequence. This additional argument is not formalized in R2.

* If the sequence is a permutation, it visits infinitely many primes.
* Conversely take a fixed value d of D that occurs infinitely often.
  When d > 1, the move d is admissible from every such term, so d q²
  occurs for every prime q > d by the argument above.
* Whenever D(x) > 1 and x occurs, D(x) occurs too. It is the least
  admissible successor, since every admissible successor is divisible
  by it. Applying this to d q² gives D(d) q for arbitrarily large q.
  Thus for h = D(d) we see h q for arbitrarily large primes q.
  If h = 1 this gives the prime criterion directly. Otherwise the Lean
  lemma `propagate` transfers this property to every admissible move
  from h. Repeatedly move to D(h) while D(h) > 1. This strictly
  decreases h and ends at a squarefree number greater than one. For
  any prime p dividing that number, move to p² and then p. Now
  `all_seen` gives every integer greater than one.
* If d = 1 we have infinitely many squarefree terms x. For each, take
  a prime p shared with its actual successor. That successor is divisible
  by p², which itself is admissible from x. Hence p² occurs, and then
  so does D(p²) = p. If these primes are unbounded we are done. Otherwise
  one p occurs in this role infinitely often. The move p² then recurs,
  so p² q² occurs for arbitrarily large primes q. Applying D gives p q,
  and again `all_seen` applies.

In particular, failure of surjectivity requires D to tend to infinity.
An outstanding task is to rule out this escape. The first-square claim
also remains open.
