# A400983

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/82073) asks for natural density one of the positive m whose ordinary Collatz orbits from m and m+1 coincide at the same time within floor(log₂ m) steps. This is the density version of Gao's conjecture, as stated in [OEIS A400983](https://oeis.org/A400983). The earlier [PR #102643](https://github.com/lefttosolve2/open-math-agents/pull/102643) closed.

Two disjoint residue classes give an unconditional lower density of 3/16. For m=8r+4, the two paths take step patterns even-even-odd and odd-even-even respectively, both reaching 6r+4 in three steps. For m=16r+2, the step patterns are even-odd-even-even-odd and odd-even-odd-even-even, both reaching 18r+4 in five steps. Apart from finitely many small m, these times are within the logarithmic cutoff. The classes have densities 1/8 and 1/16.

Direct exact iteration with precisely the cutoff in the merged statement found 265 of the first 1,000 inputs, 3,148 of the first 10,000, and 34,443 of the first 100,000. The related [A400486](https://oeis.org/A400486) applies extra conditions on halving counts and reaching 1. Its finite counts address that narrower test. The uniform density-one claim remains open.
