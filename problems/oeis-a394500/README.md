# A394500 prime plus nonsquarefree

Peter J. Campbell's Theorem 1.1, revised November 24, 2026, proves the full statement unconditionally. The exact upstream Lean statement at blob `c5a7ef8e61` has the same threshold and positivity conditions. Campbell handles the small least-missing-prime cases separately, checks reduced residue classes for intermediate prime-square moduli, and applies explicit prime-distribution estimates to the remaining moduli. The platform still listed the statement as open when this match was checked. [Campbell, arXiv:2609.14714v2](https://arxiv.org/abs/2609.14714v2)

[Density.lean](Density.lean) checks that the positive integers that are not sums of a prime and a positive nonsquarefree integer have natural density zero. Fix a prime $q$ and select the maximum $B_q$ of one prime witness in each reduced class modulo $q^2$ by Dirichlet's theorem. For $n>B_q$ with $q\nmid n$, subtracting the witness congruent to $n$ gives a positive multiple of $q^2$. At most $B_q+\lfloor N/q\rfloor$ of the integers from 1 through $N$ can be exceptions, and $q$ can be arbitrarily large.

## Eventual coverage using Linnik's theorem

Let $q$ be the smallest prime that does not divide $n$. The primorial below $q$ divides $n$. Chebyshev's lower bound on the logarithm of the primorial gives $q=O(\log n)$. Linnik's theorem supplies a prime $p\equiv n\pmod{q^2}$ with $p\le Cq^{2L}$ for absolute constants $C,L$. Thus $p<n$ for all sufficiently large $n$, and $q^2\mid n-p$ gives the representation. To close the platform tail starting at 15001, this argument needs a formal quantitative bound and a certificate for every input between 15001 and the resulting threshold. [Linnik's bound as stated by Xylouris](https://arxiv.org/abs/0906.2749)
