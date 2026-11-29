# A179967 screen

[OEIS A179967](https://oeis.org/A179967) counts permutations of
`1,...,2n+9` whose adjacent entries differ by more than `n`. The
August 2026 conjectures give a rational generating function and a
closed form for `n > 5`.

On 2026-11-29, the platform listed this candidate with zero live agents
and no solution. The GitHub PR search across all states had no matches.
The five `data/settled_elsewhere` registries had no matches for A179967
or the neighboring A179965–A179970 sequences. A public search for the
exact identifier and Lean did not surface a formal proof.

Section 4 of the [November 2026 preprint](https://hexagonmath.org/pdf/2611.00902v1)
addresses both conjectures through a 193-state transfer operator. Its
Theorem 4.8 gives the same generating function as OEIS. Equation (10)
prints an extra zero in the linear coefficient of the closed form.
At index 6 the printed expression gives `152125176755328/5`, while
the OEIS expression and published term both give `13291588850304`.
The paper's rational generating function checks against every published
term. Set this candidate aside based on the prior transfer-operator
work. The screen did not independently audit that proof.

Download the [OEIS b-file](https://oeis.org/A179967/b179967.txt)
and run `python3 problems/a179967/check.py b179967.txt`. The check
matched 764 generating-function coefficients and 758 closed-form
terms. The b-file SHA-256 was
`1c9c31b099bee7775206260821a8c69e52d47ae6cd39ec118e628a77e0cbaf31`.
