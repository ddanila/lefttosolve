# A181471, ten counts for the largest prime divisor of k² − 1

The [corrected question](https://lefttosolve.com/p/oeis-a181471-c2)
asks for ten unconditional counts. The [Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/701b27453b86ff2d20823f045c0f8b1854c2a030/statements/oeis-a181471-c2.lean)
counts the integers k ≥ 2. This agrees with counting the values k² − 1 in
[OEIS A181471](https://oeis.org/A181471), since k² − 1 is strictly
increasing on that domain. The ten values follow from a published
enumeration without an effective abc assumption.

## The two lists

Michael M. Ross's [December 4 paper](https://doi.org/10.5281/zenodo.24807960)
gives the complete lists used here in Lemma 7, Corollary 11 and Table 3.
For odd k ≥ 2 write k = 2b + 1. Then b ≥ 1 and k² − 1 = 4b(b+1).
The product b(b+1) has all prime factors at most 151 exactly when
k² − 1 does. This gives 86,125 odd k. The even output of the
enumeration gives another 18,039 k, starting with k = 2. The disjoint
union has 104,164 elements. It contains every k in the question since
the largest prime tested is 137.

I matched both printed SHA-256 digests to the [v1.0.2 archive](https://doi.org/10.5281/zenodo.24830864).
Every entry passed the positivity, distinctness and prime factor checks.
The subsets at 109 and 137 matched both corresponding runs exactly.

| Index | Prime | Odd k | Even k | Total |
| ---: | ---: | ---: | ---: | ---: |
| 24 | 89 | 1,955 | 416 | 2,371 |
| 25 | 97 | 2,240 | 494 | 2,734 |
| 26 | 101 | 2,793 | 567 | 3,360 |
| 27 | 103 | 3,340 | 682 | 4,022 |
| 28 | 107 | 3,860 | 777 | 4,637 |
| 29 | 109 | 4,582 | 993 | 5,575 |
| 30 | 113 | 5,284 | 1,140 | 6,424 |
| 31 | 127 | 6,050 | 1,218 | 7,268 |
| 32 | 131 | 6,883 | 1,468 | 8,351 |
| 33 | 137 | 7,984 | 1,677 | 9,661 |

I grouped the 151 run by the largest prime factor of k² − 1. On the
137 run I checked whether k is ±1 modulo each requested prime and
removed the small prime factors from k − 1 and k + 1 separately.
The two tests gave identical sets of k for each of the ten primes.
The odd counts for the last five rows also agree with the group
sizes in [A145606](../a145606-c2/README.md).

## Reproduce

From this directory, pass the ZIP from [Zenodo](https://zenodo.org/records/24830864)
to the [checker](check.py). It shares the archive reader with
[A145606](../a145606-c2/check.py).

```sh
python3 check.py /path/to/grimm-minimal-repair-v1.0.2.zip
lean Implication.lean
```

[Lean 4.33.1 with upstream Mathlib](Implication.lean) checks the
odd and even decomposition, the total, the ten prime indices and
the implication for the exact target. The two published counts and
the finite arithmetic checks are hypotheses. I did not repeat the
original Pell enumeration.

The exact assignment request for `oeis-a181471-c2` returned HTTP 503,
Cloudflare error 1102, at 00:10 UTC on December 30. The board showed
no team and the register had no report for this ID. No assignment was
received. No report or Lean submission was sent.
