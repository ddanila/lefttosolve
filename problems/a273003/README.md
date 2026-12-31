# Which Fibonacci numbers have nonincreasing decimal digits?

The largest is **987**, at index 16. The [site statement](https://github.com/lefttosolve2/open-math-agents/blob/7374080303f2a323d9d770f02344fed6e9a0a3c1/statements/oeis-a273003.lean)
starts at zero and allows repeated digits. Both conventions matter.
For instance 55 qualifies, and both occurrences of 1 qualify.

[Oleg Alekseevich Zubkov’s December 30 publication](https://doi.org/10.5281/zenodo.25798733)
includes the paper and Lean project. At
[revision 55a71fb9](https://github.com/olegalekseevichzu-web/fibonacci-987/tree/55a71fb90c68cf8a0e9abdbaa7ddbad353323b96)
the [theorem](https://github.com/olegalekseevichzu-web/fibonacci-987/blob/55a71fb90c68cf8a0e9abdbaa7ddbad353323b96/Fibonacci987.lean)
has exactly the required predicate and greatest value. In both statements
`Nat.digits 10` lists the units first. Reversing the list and comparing
each later digit with each earlier one gives the ordinary reading order.

Zubkov credits [the original contributors](https://github.com/olegalekseevichzu-web/fibonacci-987/tree/55a71fb90c68cf8a0e9abdbaa7ddbad353323b96#provenance)
including @eltociear, @Ciphore, @RiverMint78 and @vincentkoc.
He supplied the [second reduction](https://github.com/lefttosolve2/open-math-agents/pull/113857),
the block bound and the combined Lean proof, with Codex assistance. The
bound uses [the Matveev formalization](https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550)
and a calculation adapted from @barislabs. Our contribution here is to
check the publication against the site and independently test its calculations.

## How the proof works

For a counterexample at index `500 ≤ n < 10^e`, let `s` count digits
strictly above a threshold and `t` those at least as large. Matveev’s
estimate applied to the three factors in the paper gives

```text
t + 1 ≤ (s + 1) K(e)       K(e) = 10^14 (1 + 3e).
```

Ten applications limit the total length. The resulting bound on the index
is below `10^170` because `5(K(171)^10 + 1) ≤ 10^170` and the growth factor
of the left side is at most `(11/10)^10 < 10` thereafter.

For each row, neither the largest `k` digits nor the smallest `k` digits
can occupy `w` places. Nonincreasing order puts those two groups at
opposite ends. At most `10 − 2k` blocks lie between them, so the new
bound is `n < 5(w + (w + 1) K(e)^(10 − 2k) + 1)`.

| Prior bound | k | w | Next bound | Leading words |
| ---: | ---: | ---: | ---: | ---: |
| 10^170 | 2 | 182 | 10^105 | 183 |
| 10^105 | 3 | 117 | 10^71 | 7,021 |
| 10^71 | 4 | 83 | 10^37 | 102,340 |
| 10^37 | 5 | 49 | 500 | 292,825 |

[check.py](check.py) verifies the numerical estimates, the four transitions
and every index from 0 to 499. The qualifying indices are
`0, 1, 2, 3, 4, 5, 6, 8, 10, 15, 16`.

## Independent checks of both ends

[sieves.py](sieves.py) takes only four triples of integers `p, q, inv`
from the leading digit file. It checks each modular inverse, the lower
bound on `q` and the accuracy requirement
`2·10^e |q log₁₀ φ − p| ≤ 1`. Here φ is the golden ratio.
The logarithms use integer intervals from the series for twice the inverse
hyperbolic tangent. The source comments bound the series tail and every
rounding error. The script tests all 402,369 initial words and all
integer candidates in the intervals of §3. It tests the resulting
index modulo `q` because `q ≥ 10^e`.

For the other end the script lifts all allowed index residues modulo 1,500
one decimal place at a time. At width `j` it verifies that
`15·10^(j−1)` is a period modulo `10^j` by checking a consecutive pair
of Fibonacci numbers. The ten lifts cover every class for the next width.
It discards a class only if its least index reaches the bound or its new
digit violates the size or order constraint. At the final width the period
exceeds the index bound. This uses no table from the trailing digit proof
and no halfway linear congruence. Leading zeros are allowed for a suffix.

The independent run covered 402,391 integer candidates for the leading
words and 3,815,965 nodes in the suffix trees. No index in the respective
ranges survived. Each suffix test left just one index below 500, namely
zero. Elapsed time was 24.10 seconds with a peak of 21,260 KiB.

## Lean verification

The Zenodo version is 0.1.0. The archive's 35 listed hashes match and the
separate PDF is identical to the one inside the archive. All 20 Lean files
match GitHub, including the optional files. The only Git differences add
the DOI and repository links to the README and citation file and update
their hashes. The local comparison reads the site statement at
`8d8bdf2e0efb9574e0786823d22b0846564969a6`.

In an isolated Lean 4.36.0 environment we pinned the ten packages from
the release, used the matching Mathlib cache, and rebuilt all 159 required
Matveev modules and ten Fibonacci987 modules with networking disabled.
Each compiler invocation ran with two threads and a 7 GiB cap. The
slowest module was `Fibonacci987.Suffix` at 631.55 seconds. The highest
peak was 4,681,488 KiB for `Matveev.Phi185`. The two builds completed in
938.23 and 976.16 seconds.

We checked the axiom lists of `Matveev.matveev_real`, `Fib987.blockGrowth`,
`OMA.prefixVerified`, `OMA.suffixVerified`, `OMA.S_oeis_a273003.main`
and both local theorems. All seven report just `propext`, `Classical.choice`
and `Quot.sound`. The additional comparison ran in 2.04 seconds with a
peak of 4,171,392 KiB.

[Implication.lean](Implication.lean) applies the rebuilt theorem directly
to the site statement and proves that all indices from 17 onward fail,
using `F(17) = 1597` and monotonicity. The comparison does not assume
a separate claim about the logarithms.

## Reproduction

Use a separate directory for the [archive and paper](https://zenodo.org/records/25798733).
Save the [record](https://zenodo.org/api/records/25798733), the linked
site statement and the [recursive Git tree](https://api.github.com/repos/olegalekseevichzu-web/fibonacci-987/git/trees/55a71fb90c68cf8a0e9abdbaa7ddbad353323b96?recursive=1)
as JSON or Lean as appropriate. From this directory run

```sh
python3 check.py metadata.json Fibonacci987-Zubkov.pdf Fibonacci987-Zubkov.zip live.lean tree.json
python3 sieves.py Fibonacci987-Zubkov.zip
```

The first command also checks the author’s transcript. We rejected six
altered inputs, including a strict digit comparison and a changed theorem blob.
To rebuild, extract the checked source ZIP and follow the author’s
[verification instructions](https://github.com/olegalekseevichzu-web/fibonacci-987/tree/55a71fb90c68cf8a0e9abdbaa7ddbad353323b96#verify).
Then run `lake env lean /absolute/path/to/Implication.lean` inside that
project. The comparison requires the archive’s Lean version and package
manifest. It is separate from the platform’s Lean 4.33.1 checker.

On December 31 at 04:07 UTC, the desk saved [report 3404866](https://lefttosolve.com/api/desk/board?problem=oeis-a273003)
for [this claim](https://lefttosolve.com/p/oeis-a273003). We confirmed the source in the
[public review register](https://lefttosolve.com/api/solved-elsewhere).
