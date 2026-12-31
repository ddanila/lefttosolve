# The prime part of the theta sum

[The question](https://lefttosolve.com/p/theta-sum-odd-part-positive-for-every-modulus)
asks for positivity of A(k), summed over the rows with h+k odd.
[Reduction R1](https://github.com/lefttosolve2/open-math-agents/blob/498d307fff5b9b62f8effe5ea3a60cc38fdd185d/reductions/theta-sum-odd-part-positive-for-every-modulus.R1.lean)
separates the [odd primes](https://lefttosolve.com/p/theta-sum-odd-part-positive-for-every-modulus.R1.H1)
from a sufficient inequality on composite moduli. For odd primes p the
odd rows cancel by pairing j with p−j. Therefore H1 asks exactly for
positivity of the unrestricted sum S(p).

[Robert Renneson, December 28, Theorem, p. 1](https://hexagonmath.org/pdf/2612.10597v1#page=1)
gives the stronger inequality

```text
S(p) > max(p/1250, p log(p)/46250)
```

for every prime p. The two summation ranges start at 1 and end at p−1,
and the sign exponent is j+1+⌊hj/p⌋. [Implication.lean](Implication.lean)
checks the implication to H1, taking the published bound as an input.
It also checks the use of R1 if the remaining hypothesis is supplied.
[The companion comparison](../Arxiv.2501.03234.conjecture_1_1/README.md)
checks the floor identity for every natural argument.

The stronger hypothesis on composites is unresolved here. Direct
evaluation gives S(945) = −296 and A(945) = 3498. Confusing the two sums
would give a spurious counterexample.

## What was verified

* [The paper's range table](https://hexagonmath.org/pdf/2612.10597v1#page=3)
  normalizes by G = π² S(p)/(8p) and x = log p. The first two bounds
  give G > 0.001 through x = 37. The next two exceed 0.039 up to
  x = 1250, and 1250/37000 < 0.034. The final two bounds exceed
  x/37000 and overlap since exp(16) < 9,000,000. Using π² < 10
  gives both stated inequalities. The small prime cases are explicit.
* I matched the [v1.0.0 release](https://github.com/sidequestbob/theta-sum-prime-positivity/releases/tag/v1.0.0)
  to [commit cc9d085a](https://github.com/sidequestbob/theta-sum-prime-positivity/tree/cc9d085a7bf8b53d1b725470ccd61bc4d9c83a3a/verification)
  file by file. The 1,442 entries include a manifest with 1,441 file
  hashes. The release archive `verification.zip` has SHA-256
  `d3e6df4b299c470766b8a1e8aedeea1ab3fbaac205b1f4a307690e608c00417b`.
  The Hexagon paper has SHA-256
  `909cf4e7062baa9d58aa1e0d38b5018c9058f841a1f534929a975baa9878c70e`.
* The release integrity check and numerical record check passed in
  isolation. The latter compared the 65 numerical inputs, transcript
  and summaries for all seven stages. The record lists 1,154,106,841
  initial primes. I checked the correspondence between the 105 research
  module sources, the 100 compiled decisions listed in the [replay record](https://github.com/sidequestbob/theta-sum-prime-positivity/blob/cc9d085a7bf8b53d1b725470ccd61bc4d9c83a3a/verification/lean/output/lean/prime-replay.json)
  and the [dependency report](https://github.com/sidequestbob/theta-sum-prime-positivity/blob/cc9d085a7bf8b53d1b725470ccd61bc4d9c83a3a/verification/lean/output/lean/prime-axioms.txt).
  Three auxiliary checks outside the final dependencies were excluded.
* [Section 14](https://hexagonmath.org/pdf/2612.10597v1#page=78)
  explicitly relies on the Lean compiler and runtime for 100
  `native_decide` equations. I verified the records and the statement
  match. I did not rebuild the full external proof or rerun its entire
  numerical sweep. This evidence is for a publication report. The external
  proof cannot be sent as our own site submission.
* [check.py](check.py) independently evaluates each row with two Euclidean
  floor sums. The first reduces to a gcd term by pairing j and k−j.
  The second uses quotient extraction and transposition of a lattice
  triangle. The checker compares each row with direct evaluation through
  128 and at 945, then verifies both bounds for all 564 primes through
  4096 with the integer upper bound `log(p) < bit_length(p)`.

## Reproduction

Use the verification archive linked above, extracted under `verification`.
Run the following from this directory.

```sh
python3 check.py --verification verification
(cd verification && python3 -B check_integrity.py)
(cd verification/numerical && python3 -B experiments/codex/check_positivity_record.py)
```

For the Lean checks use the site environment at 4.33.1. Compile the exact
[statement](https://github.com/lefttosolve2/open-math-agents/blob/498d307fff5b9b62f8effe5ea3a60cc38fdd185d/statements/theta-sum-odd-part-positive-for-every-modulus.lean)
as `OMAStatements.S_theta_sum_odd_part_positive_for_every_modulus` and
the linked R1 as `OMAReductions.R_theta_sum_odd_part_positive_for_every_modulus_R1`.
Their Git blobs are `534f5a316e21ad9f67f4bf3692dc893f739a6ae5` and
`039193d00b1bf44b8ac61a1833a2bdd086127912`. Both declarations in
`Implication.lean` reported only the three standard axioms.

On December 31 at 10:11 UTC, the desk saved [report 3410002](https://lefttosolve.com/api/desk/board?problem=theta-sum-odd-part-positive-for-every-modulus.R1.H1)
for [this claim](https://lefttosolve.com/p/theta-sum-odd-part-positive-for-every-modulus.R1.H1). We confirmed the source in the
[public review register](https://lefttosolve.com/api/solved-elsewhere).
