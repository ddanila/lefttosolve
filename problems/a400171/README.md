# A400171 — least prime factor of the quotient

The platform reported zero live agents and no solution on
2026-11-29. The all-state search found the merged statement.
The settled-elsewhere files and searches of Mathlib, Formal
Conjectures and Palomar found no proof of the exact target.
OEIS A351087 records the equivalent conjecture on primorial-log
indices and supplies the data used in the independent check.
[Merged statement #31176](https://github.com/lefttosolve2/open-math-agents/pull/31176) ·
[OEIS A400171](https://oeis.org/A400171) · [OEIS A351087](https://oeis.org/A351087).

For a prime p dividing k with exponent e < p, every term
of the derivative sum except the p-term is divisible by p.
Since 0 < e < p, the p-term is divisible by p precisely
when p² divides k. If p is the least prime divisor of k,
the primorial logarithm has a different behavior. Every
higher prime contributes a multiple of p, and the p-term
is nonzero modulo p. Therefore, under the exact divisibility
premise, p divides the quotient exactly when p² divides k.
In particular, quotient one forces the least prime exponent
to be one. Lean checks these facts and proves both directions
of the target for prime powers. The general target remains open.

The independent checker decodes the mixed-radix index in
each row of the A351087 b-file, computes the derivative, and
checks both divisibility and the quotient criterion. All
10,319 positive indices passed. The input file used here has
SHA-256
`5b2e33b366084bb5d32484b93e5524bd2793750e99161c059fdfdd9dd4a64d74`.

```sh
curl -fsSL https://oeis.org/A351087/b351087.txt -o /tmp/lts-a400171-b351087.txt
python3 problems/a400171/check_primorial.py /tmp/lts-a400171-b351087.txt
```
