# A291438 for even multipliers below 1,000

The [checked proof](../../proofs/oeis-a291438.R1.H1.lean) covers all 499
positive even k below 1,000. For each k it exhibits an exponent m with
k · 3^m + 1 prime. The remaining minimality range in
[@v3ai’s PR #216190](https://github.com/lefttosolve2/open-math-agents/pull/216190)
is 1,000 ≤ k < 125,050,976,086. The parent proves the covering argument
for the upper endpoint.

Only stage H1 against parent Git blob
`7924cad86d9902be62197e974817547616ed69d3`. The competing
[PR #291770](https://github.com/lefttosolve2/open-math-agents/pull/291770)
uses the same path for a different H1 that includes the full minimality claim.
Repeat the official check against the landed parent before filing.

## Reproduction

The generator reads [the A291438 table](https://oeis.org/A291438/b291438.txt)
and uses GNU factor on each candidate prime minus one. It reuses the
[A236442 Lucas template](../a236442/lucas.lean.in) with 144 bits of fuel.
The generated Lean file verifies all factorizations, primality certificates
and witness equalities. It does not require the OEIS candidates to be least.

```sh
curl -fsS https://oeis.org/A291438/b291438.txt -o /tmp/b291438.txt
python3 problems/a291438/generate.py </tmp/b291438.txt >/tmp/a291438.lean
cmp /tmp/a291438.lean proofs/oeis-a291438.R1.H1.lean
```

The official checker accepted the file in 24.67 seconds against the
proposed parent with only the standard axioms.
