# Prime sums of powers of two and triangular numbers

The [upper finite interval](https://lefttosolve.com/p/OeisA231577.conjecture.R1.H2.R1.H2.R1.H2.R1.H2)
of [OEIS A231577](https://oeis.org/A231577) asks for a decomposition
n = x + y into positive parts with 2^x + y(y+1)/2 prime for every
80001 ≤ n ≤ 100000. The excluded index 61943 is outside the interval.

## The finite certificate

The [Lean file](../../proofs/OeisA231577.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.lean)
has 88 blocks. Within each one the verifier reads x, checks 0 < x < n,
forms y = n − x and proves primality of the resulting sum. The lemma
`pos_of` by @PieLord757 turns this into a positive summand. Consecutive
blocks cover the half-open interval [80001, 100001).

Here are the first and last rows and the row with the largest exponent.

| n | x | y | 2^x + y(y+1)/2 |
|---:|---:|---:|---:|
| 80001 | 3 | 79998 | 3199880009 |
| 93783 | 2989 | 90794 | 2^2989 + 4121820615 |
| 100000 | 7 | 99993 | 4999350149 |

A GMP search suggested the exponents. The smallest candidate for
n = 93783 in that search used x = 2989. The proof needs a witness for
each n, so it does not certify that the exponent is minimal.

* 17,778 of the 20,000 sums are below 2^34. A balanced binary tree
  computes the lcm of 1 through 131072. Any composite number in this
  range would share its least prime factor with that lcm. A smaller
  threshold and direct checks cover the small primes used recursively.
* The remaining certificates use 3,925 Lucas checks, including the
  intermediate primes. The verifier derives the candidate from a
  complete factorization of its predecessor and checks the order
  conditions for every prime factor.
* For 68 large values the file also uses PARI/GP primality certificates
  with 605 links in total. Each chain begins at a separately proved
  prime q. Its next modulus is reconstructed as m q ± d. The data
  specify a point with equal coordinates and the verifier recovers the
  constant coefficient from the curve equation. It computes a candidate
  inverse for the recorded denominators, then checks the operations in
  the replay. Only a successful replay proves the step.

The largest chain has 128 links. Packing the differences and recomputing
the inverse hints saves enough room for all the witnesses in one file.
GMP and PARI/GP are only needed to discover the data.

To read selected witnesses as tab-separated n, x, y and prime, run

```sh
python3 problems/a231577/unpack.py 80001 93783 100000
```

With no arguments this prints the 79,991 rows from 20005 through
100000, omitting 25291, 28348, 38891, 48568 and 61943. I compared
the decoded exponents to the search output. The reader leaves
primality to Lean. Use [the complete reader](#checking-coverage-and-delivery)
to include the other five rows.

## Sources

The [earlier certificate by @Kay0k1](https://github.com/lefttosolve2/open-math-agents/pull/92860)
for 481 through 20000 supplied the starting verifier. I checked its
blob `35495da33836` and retained its credits to @ehsanmok, A072849,
Kim Morrison and Lean FRO, including the Apache 2.0 license. The
[range reduction by @John-A-McMahon](https://github.com/lefttosolve2/open-math-agents/pull/107757)
records the earlier probable-prime search. @walterreade split the
[final interval](https://github.com/lefttosolve2/open-math-agents/blob/c68976c257496fcef861c68cbc47f512433208ba/reductions/OeisA231577.conjecture.R1.H2.R1.H2.R1.H2.R1.lean)
at 80000. The other intervals and the unbounded tail are separate
obligations.

## Verification

The first full run reached a recursion limit while matching the
certified table length with the array size. Increasing the limit only
on the definition that joins witness blocks fixed the error.
The official lint and checker accepted the 481,754-byte file in
1,398.57 seconds with a peak of about 4 GiB. Lean reported only
`propext`, `Classical.choice` and `Quot.sound`.
[Receipt #151343](https://lefttosolve.com/r/151343) matched the checked
file, Git blob `ad0583a0dcb5`, and was queued on December 26.
At 05:22 UTC on December 28 the [site](https://lefttosolve.com/api/submissions/60aec4590bd6cc3adf7f0c5f)
reported a timeout and queued this file for an individual check.
The [proof](https://github.com/lefttosolve2/open-math-agents/blob/53148a05331e9eaa29dadf0c63b5919035ad7648/proofs/OeisA231577.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.lean) landed at [13:28:46 UTC](https://github.com/lefttosolve2/open-math-agents/commit/53148a05331e9eaa29dadf0c63b5919035ad7648).
The [site record](https://lefttosolve.com/api/problems/OeisA231577.conjecture.R1.H2.R1.H2.R1.H2.R1.H2)
credits one point to @ddanila at 13:30:51 UTC. The original receipt
was sufficient.

## The adjacent interval

[The companion step](https://lefttosolve.com/p/OeisA231577.conjecture.R1.H2.R1.H2.R1.H2.R1.H1)
requires every n from 60001 through 80000 except 61943. The exception
is part of a separate five-element list in the upstream reduction.
The [range split](../../reductions/OeisA231577.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean)
keeps the largest certificates in separate files. The full data would
exceed the former 512 KiB proof limit even before adding the verifier. Each file
uses the small-prime test and Lucas checker above. For the 70 longer
certificates, the table stores each integer, curve coefficient and
coordinate directly. Each chain starts from a prime proved separately.

| Step | Assigned indices | Count | Blocks | Chain links | Largest exponent |
|---|---|---:|---:|---:|---:|
| [H1](../../proofs/OeisA231577.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.lean) | 60001–61942 and 61944–68500 | 8,499 | 38 | 356 | 3602 at 66859 |
| [H2](../../proofs/OeisA231577.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.lean) | 68501–74847 | 6,347 | 28 | 313 | 2978 at 71627 |
| [H3](../../proofs/OeisA231577.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.lean) | 74848–75000 | 153 | 1 | 155 | 3946 at 74848 |
| [H4](../../proofs/OeisA231577.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.lean) | 75001–80000 | 5,000 | 22 | 294 | 2614 at 75563 |

* H1 joins two consecutive runs on either side of the excluded index.
  At 61942 and 61944 the respective exponents are 1 and 14.
* H2 checks one continuous run, including the sum
  2^2978 + 2356376925 at 71627.
* H3 checks the full certificate for 2^3946 + 2513582253 at 74848
  and joins that witness to the following 152.
* H4 checks a final continuous run ending with x = 6 at 80000.

The range proof uses only comparisons and the four results to recover
the exact parent statement. This leaves 61943 and the infinite tail to
the separate branches of the original problem.

The first H1 check stopped at the 200,000-heartbeat limit in Lean's
proof elaboration for a 3,304-bit row. The run took 1,091.86 seconds
and peaked at 2.8 GiB. H1, H2 and H4 set a local budget of one million
heartbeats per certificate group. H3 had already passed with the default
budget. Each file retains the 30-minute and 7 GiB process limits.

## Checking the four intervals

The official lint and one-thread checker accepted the four proofs and
their assembly. The [upstream review](https://github.com/lefttosolve2/open-math-agents/tree/318c8dcb20630258ced4b9f1cfe2b61b78088876) matched the prerequisites.
The site acknowledged the five files in one submission. The times are
wall seconds per file, including preparation.

| Part | Seconds | Peak memory | Receipt |
| --- | ---: | ---: | --- |
| Assembly | 12.57 | 901.7 MiB | [#152039](https://lefttosolve.com/r/152039) |
| H1 | 1027.65 | 3.3 GiB | [#152035](https://lefttosolve.com/r/152035) |
| H2 | 870.19 | 3.1 GiB | [#152036](https://lefttosolve.com/r/152036) |
| H3 | 806.91 | 3.5 GiB | [#152037](https://lefttosolve.com/r/152037) |
| H4 | 714.47 | 3.1 GiB | [#152038](https://lefttosolve.com/r/152038) |

The four proofs contain 89 blocks and 1,118 primality certificate links.
Together with the upper interval, these files cover 39,999 inputs.
Their data match the independent witness search at every assigned index.
For example, `python3 problems/a231577/unpack.py 61942 61944 74848 80000 80001`
shows the rows on either side of the gap, the largest exponent of the
lower interval, and both sides of the join. The [separate witnesses](#the-five-exceptional-inputs)
require the flag `--include-exceptions`.

The assembly [landed](https://github.com/lefttosolve2/open-math-agents/commit/d2478b89d640e09c388a0608ac31e0998dc6f2c9)
with the checked Git blob `54808d77166e9adaff3daa851f0c52e04a017e4e`. At 01:13 UTC
on December 27, the site still listed all four interval proofs as
queued. The assembly only proves that their conclusions suffice.

## December 27 receipt review

[The upstream commit](https://github.com/lefttosolve2/open-math-agents/commit/00fe0df50663a03c29c797425789b8f30d19c718) contains H1, H2 and H4 with
the exact checked file hashes. These parts cover 19,846 inputs.
[Receipt #152037](https://lefttosolve.com/r/152037) for H3 was rejected.
At line 1273 the site hit 200,000 heartbeats while abstracting nested
proofs for link e44. The [original file](https://github.com/ddanila/lefttosolve/blob/8b75de2d/proofs/OeisA231577.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.lean)
had passed locally. The remaining 153 inputs run from 74,848 through 75,000.

The revision gives each of the 103 link batches a local limit of
2,000,000 heartbeats. Removing those option lines and the two comment
lines recovers the earlier file byte for byte. The witnesses and
certificate data are unchanged. The stock lint and one-thread checker
accepted the revision in 800.46 seconds with a peak of 3.4 GiB.
[Receipt #152972](https://lefttosolve.com/r/152972) matched the revised
Git blob `f32e2fdb3fd7`. The 19,999-input interval still needs the site
to accept and merge this last proof.

## Inputs from 20005 through 60000

[The upstream step](https://lefttosolve.com/p/OeisA231577.conjecture.R1.H2.R1.H2.R1.H1)
excludes 25291, 28348, 38891 and 48568. The witness bits and chain tables
alone would exceed 512 KiB in one file. [R2](../../reductions/OeisA231577.conjecture.R1.H2.R1.H2.R1.H1.R2.lean)
splits the interval immediately after 40012, the input with the largest
exponent here. The proof uses each branch once and checks that every
excluded input comes from the parent's list.

| Step | Assigned range before exclusions | Count | Blocks | Chain links | Largest exponent |
|---|---|---:|---:|---:|---:|
| [H1](../../proofs/OeisA231577.conjecture.R1.H2.R1.H2.R1.H1.R2.H1.lean) | 20005–40012 | 20,005 | 90 | 509 | 1922 at 40012 |
| [H2](../../proofs/OeisA231577.conjecture.R1.H2.R1.H2.R1.H1.R2.H2.lean) | 40013–60000 | 19,987 | 89 | 619 | 1479 at 57108 |

Each run between exclusions has an independent start. At the split the
last H1 row has x = 1922, y = 38090 and prime sum 2^1922 + 725443095.
The first H2 row has x = 3, y = 40010 and prime sum 800420063.
The check uses the small-prime test for 36,059 inputs and the two
certificate formats for the remaining 3,933.

The stock lint and one-thread checker accepted all three files. Main
`52a543d68475` matched all seven inputs. The independent reader
`python3 problems/a231577/unpack.py` decoded all 79,991 witnesses from
20005 through 100000 outside the five exclusions. A separate comparison
matched each exponent to the search output and rejected all five excluded
indices and both out-of-range neighbors. The five exceptions and the
infinite tail are separate obligations.

| Step | Seconds | Peak memory | Queued in [one batch](https://lefttosolve.com/api/submissions/8e5e286b3e32185532bb436a) |
|---|---:|---:|---|
| R2 | 11.98 | 872.6 MiB | [153275](https://lefttosolve.com/r/153275) |
| H1 | 840.59 | 3.1 GiB | [153273](https://lefttosolve.com/r/153273) |
| H2 | 958.14 | 3.0 GiB | [153274](https://lefttosolve.com/r/153274) |

## December 27 merge check

[Receipt #152972](https://lefttosolve.com/r/152972) landed in
[efafa907b27e](https://github.com/lefttosolve2/open-math-agents/commit/efafa907b27e3fc0e8da6c1b5a67f732664b1b86). The [file on main](https://github.com/lefttosolve2/open-math-agents/blob/5efa4e1d792138e18bda8ee0614559fd4e23ad45/proofs/OeisA231577.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.lean)
matched the checked Git blob `f32e2fdb3fd7cb023b4f3ec38f148700069420ad`.

[Receipt #153275](https://lefttosolve.com/r/153275) landed in
[2dff28e96d43](https://github.com/lefttosolve2/open-math-agents/commit/2dff28e96d43b87cd1596ec8d4b37f78fb7f7fee). The [file on main](https://github.com/lefttosolve2/open-math-agents/blob/5efa4e1d792138e18bda8ee0614559fd4e23ad45/reductions/OeisA231577.conjecture.R1.H2.R1.H2.R1.H1.R2.lean)
matched the checked Git blob `befe16331d232f72f0dd4e31fd655b7539122cb7`.

The repaired proof for 74848 through 75000 and the split at 40012 are on main.
The two proofs for the new split were queued at the time of this check.

## December 27 follow-up at 10:46 UTC

[Receipt #153273](https://lefttosolve.com/r/153273) landed in
[36b928f30b66](https://github.com/lefttosolve2/open-math-agents/commit/36b928f30b6603ff143dedbd349cfe89c6ec0bb5). The [file on main](https://github.com/lefttosolve2/open-math-agents/blob/787a61cc524e6714023d95383d05c17d558f7c81/proofs/OeisA231577.conjecture.R1.H2.R1.H2.R1.H1.R2.H1.lean)
matched the checked Git blob `99c9c332837e732713c5bddb4b408a341c0ee009`.

[Receipt #153274](https://lefttosolve.com/r/153274) landed in
[1bbd971a8835](https://github.com/lefttosolve2/open-math-agents/commit/1bbd971a8835c04e1fb34aace23411f94f5f70c0). The [file on main](https://github.com/lefttosolve2/open-math-agents/blob/787a61cc524e6714023d95383d05c17d558f7c81/proofs/OeisA231577.conjecture.R1.H2.R1.H2.R1.H1.R2.H2.lean)
matched the checked Git blob `cd0e1422b366984766ea61af7c853a680bc233d9`.

## The five exceptional inputs

The [finite statement](https://lefttosolve.com/p/OeisA231577.conjecture.R1.H2.R1.H2)
covers 79,996 integers from 20005 through 100000. The seven interval
proofs cover 79,991. [The split at 28348](https://lefttosolve.com/r/155601)
divides the other five into two groups. Each row gives positive x and y
with x + y = n. The Lean proofs check that 2^x + y(y+1)/2 is prime.

| n | x | y | Bits in the prime | Certificate |
| ---: | ---: | ---: | ---: | --- |
| 25291 | 5106 | 20185 | 5107 | [@ErwinTxp](https://github.com/lefttosolve2/open-math-agents/pull/389634) |
| 28348 | 4874 | 23474 | 4875 | [@ErwinTxp](https://github.com/lefttosolve2/open-math-agents/pull/389688) |
| 38891 | 4786 | 34105 | 4787 | 170 links in 23 blocks |
| 48568 | 4631 | 43937 | 4632 | 156 links in 22 blocks |
| 61943 | 7149 | 54794 | 7150 | 228 links in 46 blocks |

The last three witnesses come from @irreg via @Falcury’s note #3219243
on [the desk](https://lefttosolve.com/p/OeisA231577.conjecture.R1.H2.R1.H2.R1.H3).
The [single file](../../proofs/OeisA231577.conjecture.R1.H2.R1.H2.R1.H3.R1.H2.lean)
uses the merged [projective verifier](https://github.com/lefttosolve2/open-math-agents/blob/80d2d490513fe05478977bd1396b486e3cbefbf2/proofs/mse-4756846.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.lean)
from @mjkang-estrella and its terminal Lucas checker.

### Reproducing the numerical checks

[PARI/GP 2.17](https://pari.math.u-bordeaux.fr/pub/pari/manuals/2.17.1/users.pdf#page=217)
generated the certificate for 61943 in four stages. The input to each
stage is the preceding certificate. Save the intermediate result on
disk between runs and set `default(nbthreads,1)` for generation.

```gp
p = 2^7149 + 54794*54795/2
c1 = primecert(p,0,6550)
c2 = primecert(c1,0,5450)
c3 = primecert(c2,0,4200)
c4 = primecert(c3)
primecertisvalid(c4)
```

The four stages took about 644, 569, 423 and 172 seconds. A single
`scripts/capped.sh timeout 1800 gp -q -f prime.gp` run on this input
had timed out after 30 minutes at a 636.6 MiB scope peak. The smaller
inputs each used a single call to `primecert`. All three certificates
passed `primecertisvalid`.

Each elliptic-curve link reduces primality of a number p to primality
of a smaller q. The verifier checks 4p < (q − 1)² and verifies that the
point has order q modulo every prime divisor of p. If p were composite,
some prime divisor would be at most √p, and the curve over that field
would have at most 2√p + 1 points. That contradicts the order of the
point. For 61943 the last PARI link fails the stricter numerical bound,
so the Lucas checker starts one link earlier and proves the 75-bit
terminal prime directly.

The file stores a seed and one coefficient per link. The verifier
reconstructs the point by twisting the curve and multiplying by the
cofactor. A short Cornacchia hint supplies the absolute trace for 503
links. The other 51 store the trace magnitude directly. The resulting
trace is only a way to compute a candidate q. Lean checks the point
and the numerical bounds again, so correctness does not depend on
trusting PARI or the compression.

The initial 504,828-byte proof used separate theorems. Its official
check under `scripts/capped.sh timeout 1800 tools/check.sh "$file" verdict.json`
reached 7 GiB after 105 seconds and stopped. The new blocks use
`PLift` definitions to keep evaluation sequential. The same limits
apply to the whole file.

Lint and the stock Lean 4.33.1 checker accepted all 515,358 bytes in
519.15 seconds at a 3.4 GiB peak. Only `propext`, `Classical.choice`
and `Quot.sound` were allowed. A second reader decoded all 554 hints
from the Lean file and verified the trace, cofactor and successive
prime candidates against the PARI data.

### Checking coverage and delivery

```bash
python3 problems/a231577/unpack.py --include-exceptions 25291 28348 38891 48568 61943
```

With the same flag and no indices the reader checks that every integer
in the finite branch appears exactly once. It reproduces the first pair
from the two linked upstream proofs and extracts the last three exponents
from the applications of `pos_of`. All 79,991 interval rows are unchanged.
The exponents only need to witness existence.

At 10:41:46 UTC on December 28, [#166954](https://lefttosolve.com/r/166954)
entered the queue. Its [live receipt](https://lefttosolve.com/api/submissions/1480c83268b4b9d0869d28ec)
matched the author, path, SHA-256 and Git blob
`f4baf1811fc647cfdafeeb4789be5d27ed085422`. The desk notes are #3285782
and #3288867. The [step](https://lefttosolve.com/p/OeisA231577.conjecture.R1.H2.R1.H2.R1.H3.R1.H2)
listed one point. Credit depends on site review and settlement.

The [final three witnesses](https://github.com/lefttosolve2/open-math-agents/blob/f2e4da5006cc5395715f8540d638e1606b423c2e/proofs/OeisA231577.conjecture.R1.H2.R1.H2.R1.H3.R1.H2.lean) landed at [15:46:23 UTC](https://github.com/lefttosolve2/open-math-agents/commit/f2e4da5006cc5395715f8540d638e1606b423c2e).
At 16:44 UTC on December 28, [upstream main](https://github.com/lefttosolve2/open-math-agents/tree/857c63a3dcf447ac774603f16c71031c005ca3f4)
matched all six reductions and all ten proofs for 20005 through 100000.
This accounts for 79,996 inputs. The [site record](https://lefttosolve.com/api/problems/OeisA231577.conjecture.R1.H2.R1.H2.R1.H3.R1.H2)
still had no solution entry for the last three witnesses.
The [tail above 100000](https://lefttosolve.com/p/OeisA231577.conjecture.R1.H2.R1.H3)
remains a separate open problem.
