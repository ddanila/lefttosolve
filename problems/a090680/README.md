# A090680

[The question](https://oeis.org/A090680) asks whether every n ≥ 2
admits a prime strictly between n and n + D(n), where D(n) is the
smallest divisor of n at least as large as √n.
[The current step](https://lefttosolve.com/p/oeis-a090680.R2.H1.R1.H1)
requires every even n in 1001 through 1300. For the endpoints 1002
and 1300 the primes 1009 and 1301 suffice.

The [R2 reduction](https://github.com/lefttosolve2/open-math-agents/blob/f361eab481f259675e2d98058e7af2acc7e4ae3a/reductions/oeis-a090680.R2.lean)
by @hafidh561 proves the first thousand cases and the key lemma
`A033677_gt_sq`. The proof uses one witness q to cover every n in [x, q)
whenever q is prime and (q − x)² < x.

## Extending the coverage

[The checked file](../../proofs/oeis-a090680.R2.H1.R1.H1.lean) encodes
each group of up to 120 jumps by a maximum length and one byte per
jump. Each byte gives the difference between the maximum and the
length to take. Lean checks the inequalities, all intervening intervals
and the final endpoint. The accepted theorem `PrimeChain.through`
covers **every n from 2 through 100003090**, independent of parity.

There are 213 prime endpoints from 1031 to 16453. All exceed 512 and
are below 512², so coprimality of their product with 512! suffices.
The remaining 19,849 endpoints from 16573 to 100003091 similarly use
16384!. The balanced factorial construction comes from our
[A053000 certificate](../a053000/README.md) using @mikkolaaks0's
method of checking multiple primes by one gcd.

The official checker accepted the file on December 26 in 38.79 seconds
at a 1.9 GiB peak. The site issued [receipt #150939](https://lefttosolve.com/r/150939).
The argument does not bound the remaining infinite tail.

[Receipt #150939](https://lefttosolve.com/r/150939) landed in
[`651fa9fd1876`](https://github.com/lefttosolve2/open-math-agents/commit/651fa9fd1876d85cb32c7cdc5eaa5da6730757ab).
The [December 26 main audit](https://github.com/lefttosolve2/open-math-agents/tree/0d1b835ab4a346191ada785bf5170249caa2829c)
confirmed an exact match to the checked file.
