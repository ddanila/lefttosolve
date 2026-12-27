# A366021 through the first occurrence of 307

[The Lean proof](../../proofs/oeis-a366021.R1.H2.R1.H3.R1.H1.lean)
checks a prefix of [A366021](https://oeis.org/A366021) containing every
integer from 1 through 310. The [site step](https://lefttosolve.com/p/oeis-a366021.R1.H2.R1.H3.R1.H1)
asks about the 59 primes in 11 through 310. Once a prime occurs at
zero-based index i, taking n = B + i + 1 gives the first alternative
for any bound B. The permutation conjecture remains open.

The [published table](https://oeis.org/A366021/b366021.txt) starts at
position 1. Its 10,000 rows include 29 of those primes. The last of the
59 to appear is 307, at position 143,393. It shares a factor with both
157,798 at the preceding position and 157,491 at position 143,086.
They are respectively 514 and 513 times 307.

## Certifying a greedy choice

Write i for the number of earlier terms, t for the last term and x for
the proposed next term. Lean checks positivity, freshness, gcd(x,t) > 1
and the second gcd when x ≤ i. It must also exclude *every* smaller
admissible integer m.

Such an m would share some prime p with t. For each prime factor p of t
the checker forms the geometric sum with ratio 2ᵖ and exponents j from
0 to ⌈x/p⌉ − 1. Subtracting 1 and 2ᵖ, with natural subtraction, leaves a
mask for the multiples 2p, 3p, … below x. One bitwise intersection
checks that every one is already used. For the remaining possibility
m = p, the checker verifies p ≥ x, earlier occurrence, or failure of
the backward gcd. A sieve through 400 suffices to classify factors
up to 160,000. Each division is checked.

The data split into 141 blocks of at most 1,024 terms. A nine-bit code
usually gives the difference between the term and its index minus a
block offset. The upper 32 codes select explicit eighteen-bit values.
Each boundary stores the used set as a composite prefix, additional
bits for 1 and the primes already used, and a literal high part.
The checker reconstructs each boundary and compares the *whole* set
with the preceding computation. The induction also proves that the
decoded prefix equals the list in the statement, so every backward
reference reads the actual earlier term.

## Reproduction

Run from the root of the repository.

```sh
scripts/capped.sh python3 problems/a366021/check.py --positions
```

[The independent check](check.py) enumerates unused multiples of
each prime factor in increasing order. It retains the smallest unused
multiple as a starting point, including when that multiple fails the
backward gcd. Used values stay used, while the backward test depends
on the current position. The script compares the computed terms with
the packed data and checks every boundary. Pass `--table b366021.txt`
to compare a downloaded OEIS table too.

## Resource checks

The first full run on December 27 recomputed the entire composite sieve
inside each segment. The command
`scripts/capped.sh timeout 1800 tools/check.sh proofs/oeis-a366021.R1.H2.R1.H3.R1.H1.lean`
in the upstream checkout reached the 7 GiB limit and was killed after
157.64 seconds. No receipt was requested for that version.

The revision computes the composite sieve once and proves all 141
block checks within one theorem. That lets Lean reuse memory across
checks. The final file passed upstream lint and the stock one-thread
checker in 843.69 seconds with peak memory of 3.1 GiB. Main at
[`1d748efbaae2`](https://github.com/lefttosolve2/open-math-agents/commit/1d748efbaae2ed4e3576d93f24cd2185ab957e66)
matched the statement and all three parent reductions, including
`dcb4d56fcc02`. [Receipt #153757](https://lefttosolve.com/r/153757)
entered the site queue on December 27.

The December 27 check at 07:01 UTC confirmed that the receipt landed
in [46bf32d20dae](https://github.com/lefttosolve2/open-math-agents/commit/46bf32d20dae90e6211932fb72b33713e98423b0). The [file on main](https://github.com/lefttosolve2/open-math-agents/blob/d47f77f007a151974dec43530d77c26b5808c2a1/proofs/oeis-a366021.R1.H2.R1.H3.R1.H1.lean)
matched the checked Git blob `33ef97fbd1564fadd518b8ad617b60bc9153e629`.
