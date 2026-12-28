# A259783 — width-ten derangements

The upper recurrence of order 92,890 has [landed](https://github.com/lefttosolve2/open-math-agents/blob/8450d4c32d744168a62116dbc6c8f36b7499a7cd/proofs/oeis-a259783.R1.H1.lean). The [remaining obligation](https://github.com/lefttosolve2/open-math-agents/blob/8450d4c32d744168a62116dbc6c8f36b7499a7cd/reductions/oeis-a259783.R1.lean) is minimality. Its Padé lemma accepts 185,780 moments modulo five and a reduced rational generating function matching that prefix.

## Replaying the published certificate

On November 29, 2026, [minho1511 published the lower bound](https://pcwiseai.com/oeis-a259783-minimum-recurrence-order/) with a [data archive](https://pcwiseai.com/wp-content/uploads/2026/11/minho1511-A259783.zip). The archive includes a second CPU calculation. The checks below use the author's binary data, a separate local implementation of the column transfer and Python integer arithmetic. They run without executing any code from the archive.

Run from the root of this repository.

```sh
work=$(mktemp -d)
curl -fsSL https://pcwiseai.com/wp-content/uploads/2026/11/minho1511-A259783.zip -o "$work/data.zip"
curl -fsSL https://oeis.org/A259783/b259783.txt -o "$work/prefix"
scripts/capped.sh timeout 1800 g++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic \
    problems/a259783/transfer.cpp -o "$work/transfer"
scripts/capped.sh timeout 1800 python3 problems/a259783/audit.py \
    "$work/data.zip" "$work/prefix" "$work/transfer"
```

In [the transfer](transfer.cpp), just before row t the 20 bits represent free columns t − 10 through t + 9. Rows and columns start at zero. Initially only the high ten bits are set. Introduce t + 10, choose one free column other than t and slide the window. If t − 10 is free we must choose it now, since no later row reaches it. Every move keeps ten bits set. Returning to the initial state after n rows means exactly the columns from n through n + 9 remain free. Each path thus counts one allowed permutation and each such permutation gives one path.

The December 28 run checked all 185,900 terms modulo 65,521 using 184,756 states. All 176 terms in the [OEIS table](https://oeis.org/A259783/b259783.txt) agreed modulo the same prime. [The polynomial check](audit.py) pins the archive digest, tests primality by trial division and performs exact convolutions. Each coefficient before reduction is at most 92,891 × 65,520², so packing in base 2⁵⁶ causes no carries.

For d = 92,890 let S contain the observed terms, Q the degree-d denominator and P the coefficients of SQ below d. We found deg P = 92,870, all coefficients of SQ − P through degree 185,899 zero, and UP + VQ = 1 for the archived U and V. These satisfy the hypotheses of [`BandwidthPade.from_prefix`](https://github.com/lefttosolve2/open-math-agents/blob/f019b91f0fd978dd2a55b4fd26fe112e5c392853/reductions/oeis-a259783.R1.lean#L199-L214), which works for any prime. In particular its shifted matrix uses a(i + j + 1), so the conclusion covers the exact finite window in H2 for every order below d.

The complete run took 72.54 seconds and peaked at 73,196 KiB. Truncating the input at 42 terms and changing term 33 both failed at the expected index. Changing coefficient d of S failed the Padé check. Changing the constant term of U failed the Bézout check at degree zero.

This is an external computational verification. The Lean proof connecting this transfer to the sequence and checking the data is still missing. On December 28 the [public register](https://lefttosolve.com/api/solved-elsewhere) already listed the parent, and the desk declined R1.H2 with `not_found_or_solved`. No additional report or proof was filed.

## Cyclic transfer experiment

[Cyclic.lean](Cyclic.lean) adapts the packed frontier in [the width-nine proof](https://github.com/lefttosolve2/open-math-agents/pull/200013/files). Instead of permuting all 20 address bits each step, walk the pair of oldest slots backwards around a ring. In step one these are slots 9 and 19. After ten steps the two halves exchange roles. The two passes commute because their sets of affected bits are disjoint. The empty state is fixed by relabeling.

In each pass, flip the oldest bit. For each of the other nine positions in the opposite half, a second option exists if the oldest bit was clear and that position was set. Clear the latter and leave the oldest bit clear. The paired oldest slot is excluded to forbid a fixed point. This gathers all nine contributions before modular reduction.

A lane can receive ten residues of at most four. Six bits suffice. Replace x by its low four bits plus the high two since 16 ≡ 1 mod 5. The result is at most 16. Conditional subtraction of ten then five leaves the residue. The scalar lemma checks every input from 0 to 40.

The Lean kernel verifies the list of 50 outputs against residues from the [published table](https://oeis.org/A259783/b259783.txt), starting at n = 1. The proof does not identify this implementation with the permutation count for all n or certify the Hankel rank.

## Resource test on 2026-12-12

Run `scripts/capped.sh lake env lean problems/a259783/Cyclic.lean` with the pinned Lean 4.33.1 environment. To measure a shorter prefix replace `run 10 5` by `run 10 k` and compare against `reference.take (k * 10)`, using a literal k. Separate single-thread runs under GNU time gave these peaks.

| Transitions | Peak RSS in KiB |
| ---: | ---: |
| 10 | 2,663,388 |
| 30 | 4,062,344 |
| 50 | 5,448,192 |

The observed increase is about 68 MiB per transition in this implementation. A linear extrapolation reaches 7 GiB near 77 steps. This is an estimate, not a lower bound. Even 100-step intervals would need 1,857 intermediate states. Storing one unrestricted residue per transpose orbit in base five takes about 26 KiB per state before source encoding. That scheme alone would exceed 47 MiB, more than 26 times the [1,850 KiB proof limit](../../RUNBOOK.md#submission-limits). Revisit with a way to share or recompute boundaries cheaply, or an independent proof of minimality.
