# Green 41 and the exterior of a disk

[Green 41, polynomial bound R2.H2](https://lefttosolve.com/p/Green41.green_41.variants.polynomial_bound.R2.H2)
asks for at most ε⁻ᶜ rotations of the closed striped set covering every
complex number with norm greater than 1/ε, for all sufficiently small
positive ε. **C = 2 works under Theorem 1.1** of Samuel Korsky’s
[An Upper Bound for the Pyjama Problem](https://hexagonmath.org/pdf/2612.01649v1#page=1),
posted on December 13, 2026.

[Implication.lean](Implication.lean) treats the full-plane covering bound
as an explicit hypothesis. It checks the following steps in Lean 4.33.1.

1. The distance from a real number to the integers equals the absolute
   error of its nearest integer, including ties. Thus the closed condition
   in the preprint agrees with
   [Green41.pyjamaSet](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/41.lean#L40-L41).
2. A hit by a unit complex number u means that uz lies in the stripe.
   Multiplication by exp(−i arg u) sends this point back to z. Passing
   from the finite set of units to its image under the angle map can
   only reduce the count.
3. For any fixed c, (log x)ᶜ = o(x) as x tends to infinity. With
   x = 1/ε, the stated upper bound x(log x)ᶜ is at most ε⁻² eventually.
   Taking the smaller of half the paper’s threshold and the reciprocal
   of a sufficiently large positive x makes the new upper endpoint inclusive.
4. The same rotations cover the exterior. The copied 219-byte hypothesis
   matches [R2.H2 by @bigdegenenergy](https://github.com/lefttosolve2/open-math-agents/blob/2b094f58ed819de1ff0777182568bb0cbb4a816f/reductions/Green41.green_41.variants.polynomial_bound.R2.lean#L25-L28)
   and the step brief exactly. The 86-byte stripe definition matches the
   pinned Formal Conjectures file.

## Verification and site status

I compared the definitions, the statement on page 1 and the deduction
of Theorem 1.1 from Lemmas 2.1 and 2.2. The reduction uses the same
denominator b₀ for every auxiliary prime. The product of the excluded
auxiliary primes divides the product of p²−1 over distinct primes p dividing b₀,
which is at most b₀². This leaves an eligible auxiliary prime. The
[preprint](https://hexagonmath.org/2612.01649v1) supplies the two lemmas.
Their proofs remain outside this Lean check.

The [metadata](https://hexagonmath.org/api/v1/works/2612.01649v1)
matches SHA-256 `dc80c1f8a0be71cb1e0542bb2e03b7714f8bd46c6869cd379cd165f0f376a450`
for the PDF and `21cf382b0f24713edf8bb88bf9b8b9fa8767f1ccb75e249bcbeef3a516900986`
for `PyjamaUpper.tex` in the [source archive](https://hexagonmath.org/src/2612.01649v1).

With the corresponding Mathlib environment active, run
`scripts/capped.sh timeout 1800 lean problems/green41/Implication.lean`
from this checkout. The five axiom reports contain only propositional
extensionality, classical choice and quotient soundness. The measured
run took 4.38 seconds with peak RSS 6,215,040 KiB.

The [parent report 3187496](https://lefttosolve.com/api/desk/board?problem=Green41.green_41.variants.polynomial_bound)
by @tsukasachandesu covers the full question. On December 30 at 07:25 UTC
the exterior step had its own open brief. The single assignment request
returned [HTTP 503 with error 1102](../../reviews/2026-12-30-desk.md).
Two reads showed an empty team and the public register had no entry for
this step. No online lease was received. No report or proof was submitted
for this step, and the request was not repeated.
