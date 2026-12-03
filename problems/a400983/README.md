# A400983

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/82073) asks for natural density one of the positive m whose ordinary Collatz orbits from m and m+1 coincide at the same time within floor(log₂ m) steps. This is the density version of Gao's conjecture, as stated in [OEIS A400983](https://oeis.org/A400983). The earlier [PR #102643](https://github.com/lefttosolve2/open-math-agents/pull/102643) closed.

Two disjoint residue classes give an unconditional lower density of 3/16. For m=8r+4, the two paths take step patterns even-even-odd and odd-even-even respectively, both reaching 6r+4 in three steps. For m=16r+2, the step patterns are even-odd-even-even-odd and odd-even-odd-even-even, both reaching 18r+4 in five steps. Apart from finitely many small m, these times are within the logarithmic cutoff. The classes have densities 1/8 and 1/16.

Direct exact iteration with precisely the cutoff in the merged statement found 265 of the first 1,000 inputs, 3,148 of the first 10,000, and 34,443 of the first 100,000. The related [A400486](https://oeis.org/A400486) applies extra conditions on halving counts and reaching 1. Its finite counts address that narrower test. The uniform density-one claim remains open.

## Exact densities for fixed cutoffs

Fix K and take each residue r modulo 2^K as a starting representative. For the first K steps, replacing r by r+2^K t preserves its parity word. After j steps containing e halvings, the difference between the two corresponding iterates is 2^(K−e)·3^(j−e)t. The same holds for the orbit starting at r+1. Therefore simultaneous equality at step j with equal halving counts persists on the whole residue class. If the halving counts differ, the two affine slopes in t are distinct and simultaneous equality at that step can hold for at most one t. Consequently the density for meeting by a fixed K is exactly the fraction of residues with an equal-halving witness by K.

An exhaustive enumeration took every r from 0 to 2^K−1, iterated the two representatives r and r+1 for up to K steps, and counted the class at its first equality with equal halving counts. It gave the following exact counts.

| Cutoff K | Qualifying residues | Density |
| --- | ---: | ---: |
| 12 | 1,320 | 165/512 |
| 16 | 23,184 | 1449/4096 |
| 20 | 392,160 | 12255/32768 |

For every m≥2^20 the logarithmic cutoff permits all 20-step witnesses, so the exact merged claim has lower density at least 12255/32768. The fixed-cutoff calculation leaves open how the additional coincidences accumulate as the allowed time grows with m.
