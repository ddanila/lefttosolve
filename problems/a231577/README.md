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

With no arguments this prints all 20,000 rows. I compared the decoded
exponents to the search output. The reader leaves primality to Lean.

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
