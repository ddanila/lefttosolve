# MO 157178 — Separating two adjoint images

[Exact registered statement](sources/statement.lean) · [MathOverflow question](https://mathoverflow.net/questions/157178/adjoint-orbit-of-two-vectors)

The statement blob `6ac27b39f532e15703b3d5716a1479932200b112` was present
at upstream `38f41c944ad9b7da5c4f5080ab2a322a480e8099`, with no root
proof. The signed queue had no pending exact-path receipt at the screen.

## An argument for the registered claim

Average a positive inner product on the Lie algebra V over the adjoint
action of G. The adjoint representation on V is irreducible
over ℝ. In detail, a proper nonzero invariant subspace I is an ideal.
Its orthogonal complement J is also an ideal and [I,J] = 0. The center
of V is zero because the center of the connected nonabelian group is
a proper closed normal subgroup, hence discrete. Therefore J cannot
be abelian, since an abelian J commuting with I would be central.
The kernel of the adjoint action on J is then a proper closed normal
subgroup containing the one-parameter subgroups from I. This contradicts
discreteness of that kernel.

For the specified nonzero normal w, let ℓ(z) = B(z,w). Nondegeneracy of
the positive-definite B makes ℓ nonzero. Put
`f(g) = ℓ(Ad_g u)` and `h(g) = ℓ(Ad_g v)`.
For an orthonormal basis eᵢ of the invariant inner product, define Dᵢ
by differentiation along g exp(teᵢ). Then Δ = Σᵢ Dᵢ² acts on matrix
coefficients by the Casimir operator Σᵢ ad(eᵢ)² on the vector argument.
In what follows ∇ denotes the tuple of Dᵢ derivatives. Haar probability
is right invariant on the compact group. Differentiating the invariant
integral of a smooth function along g exp(teᵢ) gives ∫ DᵢF = 0, with
differentiation under the integral justified by compactness. The
product rule gives integration by parts for Dᵢ and hence for Δ.
This avoids building the Riemannian metric or its volume form.
The operator is symmetric and commutes with the adjoint action, so
irreducibility makes it a scalar −λ. It is negative definite because
its quadratic form is minus the sum of the squared norms of the
brackets [eᵢ,z], and the Lie algebra center is zero. Thus both functions
satisfy Δf = −λf and Δh = −λh for the same λ>0. Neither is identically
zero, since the adjoint orbit of each nonzero vector spans V.

## Global integration with smooth test functions

Suppose f h ≥ 0 everywhere. Set s = f + h and d = f − h, so |d| ≤ |s|.
Both s and d satisfy the same eigenfunction equation. For δ>0, set
r_δ = ds/(s²+δ) and test the equation for s with the globally smooth
function d²s/(s²+δ). Also test the equation for d with d. Integration
by parts on the compact group gives

```text
∫ |∇d − r_δ∇s|²
  = λ ∫ δ d²/(s²+δ) + ∫ δ d²/(s²+δ)² |∇s|².
```

Indeed the gradient of the first test is
`2r_δ∇d + d²(δ−s²)/(s²+δ)² ∇s`. Subtracting the test identity for s
from the one for d and completing the square gives the formula.

The first integral on the right is bounded by δ times the volume.
The coefficient of |∇s|² in the second integral is bounded by 1/4,
since d² ≤ s² and 4δs² ≤ (s²+δ)². It tends pointwise to zero, including
where s=0, because d=0 there. Thus the right side tends to zero by
dominated convergence. On the open set where s≠0, Fatou's lemma
gives ∇d = (d/s)∇s almost everywhere and then everywhere by continuity.
Consequently d/s is constant on any connected component of that open
set. The open set is nonempty because f is nonzero and |d| ≤ |s|. This
argument uses smooth global tests and does not require the strong
minimum principle or Sobolev spaces on a nodal domain.

On one such component let d = a s. Analyticity of the matrix
coefficients extends this equality to the connected group. If a=1
or a=−1 it makes h or f identically zero, respectively, which is
impossible. Since |a| ≤ 1, the equality gives h = cf with
c = (1−a)/(1+a)>0. Then ℓ(Ad_g(v−cu))=0 for every g. By irreducibility,
v=cu, and their two B-unit norms give c=1, contradicting distinctness.

The continuation step can also be expressed purely in representation
terms once the coefficients are analytic along one-parameter subgroups.
If the coefficient of a vector z vanishes on an open neighborhood of
g₀, for each Lie algebra direction Y the function
t ↦ ℓ(Ad_g₀ exp(t ad(Y)) z) vanishes everywhere by the one-variable
identity theorem. More generally, fix a finite list Y₁, …, Y_k. The
coefficient along g₀ exp(t₁Y₁) ⋯ exp(t_kY_k) vanishes near the origin
in ℝᵏ, so repeated one-variable continuation makes it vanish on all
of ℝᵏ. Products of such exponentials generate the connected group.

This is a written proof route. Formalization still needs the averaged inner
product and Casimir calculation, the Haar integration differentiation,
and continuation for adjoint coefficients.
