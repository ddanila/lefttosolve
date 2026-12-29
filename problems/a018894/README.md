# A018894 and the restricted prime deletion test

[NOELOO6’s counterexample](https://github.com/NOELOO6/lean-conjecture-proofs/blob/e3fe907d9ea000f0f5bfd3acb51435fd53fc0beb/Research/A018894/README.md) from November 30 builds on samyycX’s work. @Valdemar1703 [identified it for the parent](https://lefttosolve.com/api/desk/board?problem=oeis-a018894). The original statement is due to Sudharsan Rajendiran. The [remaining step by @walterreade](https://github.com/lefttosolve2/open-math-agents/blob/ad28aa0f4f9621b6503d4ef5e5767094b2c98c60/reductions/oeis-a018894.R2.H2.R1.lean#L15-L16) only compares a quotient with earlier records **divisible by the deleted prime**. The same example refutes it.

Write $F(n)=\sigma(n)/\varphi(n)$ and let $N$ be the published 33,491-digit strict record. For any prime $p$ dividing it, $N/p$ fails to set a record. Choose the first positive $r<N/p$ with $F(r)\ge F(N/p)$. All earlier values are strictly lower, so $r$ sets a record. If $p$ did not divide $r$, multiplicativity and [the inequality already proved for R2.H1](https://github.com/lefttosolve2/open-math-agents/blob/ad28aa0f4f9621b6503d4ef5e5767094b2c98c60/proofs/oeis-a018894.R2.H1.lean) would imply

$$F(pr)=F(p)F(r)\ge F(p)F(N/p)\ge F(N).$$

This contradicts $pr<N$. Thus every such obstruction contains the deleted prime. [Implication.lean](Implication.lean) checks this argument and the direct implication from a table. Its record data and the earlier inequality are explicit hypotheses. It uses only the standard axioms of Lean.

## Independent calculation

Both verifiers at the pinned publication passed on December 29. [check.py](check.py) also constructs an explicit table by a different calculation. For each deletion it picks the *earliest maximizer* below the cutoff. The same 36 records suffice for all 7,580 primes, and every comparison is strict.

* The input exponents, prime count and SHA-256 of the decimal expansion are checked. The largest possible support below $N$ has 7,610 primes. The next prime is $Q=77479$.
* Use the published record bounds. A record uses consecutive primes with decreasing or equal exponents. At $p$, the exponent is below $2d$ for the least $d$ with $p^d>Q$. At most one prime above $\sqrt Q$ can have exponent exceeding one. Thus all primes after the 60th, 281, have exponent one when present.
* For each fixed prefix length discard a prefix if a smaller one attains at least its ratio. Appending the same coprime suffix preserves this comparison even when the new exponents are out of order. Shorter supports are bounded separately. There are 3,032 surviving prefixes of length 60.
* For each prefix, start with the longest tail below $N$. Remove successive final primes through the first tail below $N/77153$. Shorter tails have lower ratios and the retained one fits below every cutoff. This leaves 6,065 candidates. Their maximum below $N$ agrees with the published verifier’s previous record.
* Sweep the cutoffs in increasing order, retaining the first maximizer on ties. The least positive maximizer below any cutoff is itself a record. Thus it occurs in the search as long as it beats the bound for smaller supports. The program checks this and the three conditions $r<N/p$, $p\mid r$ and $F(r)>F(N/p)$ for each prime.

In [obstructions.tsv](obstructions.tsv) each inclusive interval covers its primes. The record is the product of the first `support` primes times `extra`. [replay.py](replay.py) independently reconstructs these integers with a sieve and full integer products. It verifies coverage, divisibility, sizes and ratios without relying on the normalized fractions used in the search. Record maximality comes from the search and its mathematical bounds.

```sh
cd problems/a018894
python3 check.py --table > /tmp/a018894-table
tail -n +5 /tmp/a018894-table | diff -u obstructions.tsv -
python3 replay.py
```

With Lean 4.33.1 and upstream Mathlib on the search path, run `lean Implication.lean`. The finite computation is external to Lean. The desk returned HTTP 503 with Cloudflare error 1102 on December 29 at 22:38 UTC. No assignment was received and no report or proof was submitted for this step.
