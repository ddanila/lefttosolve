# A259783 — width-ten derangements

The upper recurrence of order 92,890 has [landed](https://github.com/lefttosolve2/open-math-agents/blob/8450d4c32d744168a62116dbc6c8f36b7499a7cd/proofs/oeis-a259783.R1.H1.lean). The [remaining obligation](https://github.com/lefttosolve2/open-math-agents/blob/8450d4c32d744168a62116dbc6c8f36b7499a7cd/reductions/oeis-a259783.R1.lean) is minimality. Its Padé lemma accepts 185,780 moments modulo five and a reduced rational generating function matching that prefix.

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

The observed increase is about 68 MiB per transition in this implementation. A linear extrapolation reaches 7 GiB near 77 steps. This is an estimate, not a lower bound. Even 100-step intervals would need 1,857 intermediate states. Storing one unrestricted residue per transpose orbit in base five takes about 26 KiB per state before source encoding. That scheme alone would exceed 47 MiB against a 512 KiB file limit. Revisit with a way to share or recompute boundaries cheaply, or an independent proof of minimality.
