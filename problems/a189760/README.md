# A189760 · Arithmetic derivative chains ending at 5

[OEIS A189760](https://oeis.org/A189760) asks about minimal starting values.
The [Lean problem](../../reductions/oeis-a189760.R1.lean) asks whether every
depth occurs. The reduction proves this is equivalent to an infinite sequence
of distinct numbers starting at 5 in which each term is the arithmetic
derivative of the next. Each node x ≥ 2 has finitely many predecessors bounded
by x², so arbitrarily deep descendants force some child to have arbitrarily
deep descendants too.

## A verified finite branch

The [H1 certificate](../../proofs/oeis-a189760.R1.H1.lean) starts at
85701300747698483935515603253999212951427298579570953536035144518
and reaches 5 after 45 derivatives. Suffixes give every depth through 45.
Minimality is unknown.

Start with 94 → 49 → 14 → 9 → 6 → 5. Given 2r, find odd primes p and q
with p + q = 2r and s = pq − 2 prime. Then the product rule gives
2s → pq → 2r. The [generator](generate.py) records twenty choices of p
and builds recursive Lucas certificates. To reproduce from the repository
root with SymPy installed, run

```sh
scripts/capped.sh python3 problems/a189760/generate.py > /tmp/a189760.lean
cmp /tmp/a189760.lean proofs/oeis-a189760.R1.H1.lean
```

## Remaining question

H2 asks for such a pair for every prime r ≥ 2²⁰⁰. H1 reaches this range
and the construction stays in it. The reduction proves that for each
prime modulus one can avoid divisibility of all three expressions p,
2r − p and p(2r − p) − 2. Simultaneous primality remains open.
H2 is sufficient for an infinite branch. Other branches could exist.
