# Finding 2 in the ternary digits of powers of two

## Sixteen classes modulo 162

[The Lean proof](../../proofs/Arxiv.2107.12475.CollatzLike.R1.H2.R3.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1.lean) covers the sixteen residue classes
modulo 162 in [the H1 statement](https://github.com/lefttosolve2/open-math-agents/blob/3b39593404241db5edb90667c38a1c2c404c4abd/reductions/Arxiv.2107.12475.CollatzLike.R1.H2.R3.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.lean#L39-L42).
For every such exponent in `774840978 < n ≤ 2324522934`, the base-three
expansion of `2^n` contains a 2. The [unbounded conjecture](https://arxiv.org/abs/2107.12475)
for all exponents above 8 remains open here.

### Proof

Euler's theorem gives the period `2·3^k` for powers of two modulo
`3^(k+1)`. The ternary digit at position `k`, starting from position zero,
therefore depends only on the exponent modulo `2·3^k`. Each step replaces
one residue by three possible lifts. Any lift whose digit is 2 settles the
entire progression.

I extended [@bigdegenenergy’s proof of the preceding interval](https://github.com/lefttosolve2/open-math-agents/blob/3b39593404241db5edb90667c38a1c2c404c4abd/proofs/Arxiv.2107.12475.CollatzLike.R1.H2.R3.H3.R1.H3.R1.H3.R1.H3.R1.H1.lean)
by one level. The first six lifts give 1,024 subtrees. Another eight lifts
settle the digits through position 18. For each surviving residue strictly
below `2·3^18`, Lean tests both larger representatives below `2·3^19`
using modular multiplication modulo `3^39`. The table of exceptions has
183 exponents, which Lean checks by binary powering modulo `3^56`.
The upper endpoint follows separately from the valuation lemma
`valDigit0_15` at `v = 19, w = 1, i = 1`.

### Independent check

Run `scripts/capped.sh python3 problems/arxiv-2107.12475/check.py`.
The [verifier](check.py) recomputes each modular power from scratch
without Lean’s multiplication table. It counts exponents by subtracting
the two progression counts at the endpoints. Every lift up to position
18 leaves exactly two of three possible children.

| Computation | Count |
| --- | ---: |
| Exponents in the sixteen progressions | 153,055,008 |
| Settled by position 18 | 152,530,720 |
| Remaining exponents checked directly | 524,288 |
| First 2 at position 39 or later | 183 |

The verifier compares the reconstructed exceptional set with both the
global table and the per-subtree lists in the Lean file. The latest first
2 occurs at position 53. The endpoint's first 2 occurs at position 21.

### December 27 filing

The official lint and one-thread checker accepted the file in 209.44 seconds
at a peak of 1.6 GiB. Main at [870b3f498736](https://github.com/lefttosolve2/open-math-agents/tree/870b3f4987365c75f039b40fbee1c9ca54050d05)
matched the reductions and checker inputs. [Receipt #153984](https://lefttosolve.com/r/153984)
was queued at 05:13 UTC. The live record matched the checked Git blob
and SHA-256.

## 112 classes modulo 1062882

[The first half](FirstBand.lean)
checks the 112 residue classes given in the [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/b77b2c2dfe15c1698a590fefc585bd21bdbbda01/reductions/Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R1.H1.R2.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.lean#L20-L44).
In the interval 83,954,923,415 < n ≤ 94,415,276,618, each qualifying n
has some i < 64 for which ⌊2ⁿ / 3ⁱ⌋ is 2 modulo 3.

The proof adapts [@bigdegenenergy’s preceding interval](https://github.com/lefttosolve2/open-math-agents/blob/b77b2c2dfe15c1698a590fefc585bd21bdbbda01/proofs/Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R1.H1.R2.H1.R1.H3.R1.H2.R1.H4.R1.H1.lean).
The starting modulus is 2·3¹². Choose the first integer in the interval,
83,954,923,416, as origin. It is a multiple of that modulus, so the
offsets have exactly the original residues. After nine lifts the modulus
is 2·3²¹, larger than the maximum offset. Every surviving class now
contains at most one exponent. Lean checks the higher digits on those
leaves using the residue of the power modulo 3⁶⁴.

[The independent scan](scan64.py) computes every modular power separately.
It checks all 1,102,304 qualifying exponents. The latest first occurrence
of 2 is at position 46 for n = 87,228,680,552, with positions starting at zero.

```sh
scripts/capped.sh python3 problems/arxiv-2107.12475/scan64.py
```

### Build notes

The first one-thread run of
`scripts/capped.sh timeout 1800 tools/check.sh proofs/Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R1.H1.R2.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.H1.lean`
from the upstream checkout reached the 7 GiB limit and was killed
after 45.28 seconds. It was still compiling the [merged 39,366-residue
calculation](https://github.com/lefttosolve2/open-math-agents/blob/b77b2c2dfe15c1698a590fefc585bd21bdbbda01/reductions/Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R1.lean#L101-L140).
Lean had not begun the new theorem.

To measure the cost of the dependency alone, I ran
`CAP_GB=16 scripts/capped.sh timeout 420 lake env lean -j1 -DElab.async=false OMAReductions/R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1.lean`
without writing any compiled files. The unchanged dependency took 58.24
seconds and peaked at 9.3 GiB. This exploratory run did not check the new proof.

The [standalone proof](FirstBand.lean) copies the exact class list and H1
from the parent and imports Mathlib. Lean accepted the isolated theorem in 24.38 seconds
with a 926.1 MiB peak. A second check of the committed file took 24.46 seconds
and reported only `propext`, `Classical.choice` and `Quot.sound`. Desk result
3226730 records the calculation. The
full site check is still required. No receipt was requested.

The site version replaces the declarations before the credit line with
the following two imports and one blank line. The proof body is identical.

```lean
import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
import Mathlib
```

The SHA-256 of that linted file is
`2253de8762fddf4775231903895f7a52077cd3a6fd84384b832932d660cddcf5`.
