# Positivity of the theta sum at odd primes

[BBMXZ, Conjecture 1.1](https://arxiv.org/pdf/2501.03234#page=1) asks
about odd primes above 5. The [Lean catalogue](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean#L34-L66)
also includes 3 and 5.

[Renneson's theorem](https://hexagonmath.org/pdf/2612.10597v1#page=1)
covers all primes. In [Implication.lean](Implication.lean), `catalog`
assumes only the original range and checks the additional primes in
the kernel. The values are S(3) = 2 and S(5) = 4. The proof of
`floorSum` identifies the catalogue's rational floor with natural division
on every argument. Hence `same` identifies this root exactly with
[the odd-prime step in the all-moduli reduction](../theta-sum-odd-part-positive-for-every-modulus/README.md).
The three comparisons compiled with Lean 4.33.1 and used only the
standard axioms. The published theorem is an explicit input.

See the [verification notes](../theta-sum-odd-part-positive-for-every-modulus/README.md#what-was-verified)
for the paper, its 100 compiled decisions and the independent finite
checks. The [release examples](https://github.com/sidequestbob/theta-sum-prime-positivity/blob/cc9d085a7bf8b53d1b725470ccd61bc4d9c83a3a/verification/lean/experiments/codex/CheckPrimeStatement.lean)
spell out both forms of the sum.

I checked the separate [handout exclusion](https://github.com/lefttosolve2/open-math-agents/blob/1194762764696a6af0009930de40e60d21da230a/data/settled_elsewhere/not_handed_out/list.json)
for `R1.H2.R1.H2`. It concerns a stronger, false inequality in one
proposed route. This comparison uses neither that step nor the implication
from that reduction. Compile the catalogue module at the linked pin
(blob `8c51e54f06022f856ef5ef41168cde8afa3b625c`) and the two modules
in the companion instructions before checking `Implication.lean`.

On December 31 at 10:13 UTC, the desk saved [report 3410045](https://lefttosolve.com/api/desk/board?problem=Arxiv.2501.03234.conjecture_1_1)
for [this claim](https://lefttosolve.com/p/Arxiv.2501.03234.conjecture_1_1). We confirmed the source in the
[public review register](https://lefttosolve.com/api/solved-elsewhere).
