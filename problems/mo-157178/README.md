# MO 157178 — Separating two adjoint images

[Exact registered statement](sources/statement.lean) · [MathOverflow question](https://mathoverflow.net/questions/157178/adjoint-orbit-of-two-vectors)

The statement blob `6ac27b39f532e15703b3d5716a1479932200b112` was present
at upstream `38f41c944ad9b7da5c4f5080ab2a322a480e8099`, with no root
proof. The signed queue had no pending exact-path receipt at the screen.

## An argument for the registered claim

Average a positive inner product on the Lie algebra V over the adjoint
action of G. Its adjoint-invariant inner product induces a bi-invariant
Riemannian metric on G. The adjoint representation on V is irreducible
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
For an orthonormal basis eᵢ of the invariant metric, their Laplacian
acts on the vector argument by the Casimir operator Σᵢ ad(eᵢ)².
This follows by differentiating twice along g exp(teᵢ) and summing.
The operator is symmetric and commutes with the adjoint action, so
irreducibility makes it a scalar −λ. It is negative definite because
its quadratic form is minus the sum of the squared norms of the
brackets [eᵢ,z], and the Lie algebra center is zero. Thus both functions
satisfy Δf = −λf and Δh = −λh for the same λ>0. Neither is identically
zero, since the adjoint orbit of each nonzero vector spans V.

Suppose f h ≥ 0 everywhere. A positive nodal domain Ω of f exists
because f integrates to zero on the compact group. On Ω we have h ≥ 0;
the strong minimum principle gives h>0 there. At any boundary zero
of f, both signs of f occur arbitrarily close by. Otherwise either f
or −f would be a nonnegative superharmonic function with an interior
zero on a neighborhood, forcing it to vanish there. The matrix
coefficients are real analytic and G is connected, so local
vanishing would imply global vanishing. Hence h = 0 on ∂Ω by continuity
and the sign condition.

Both f and h restricted to Ω belong to H₀¹(Ω). For each one, its
positive truncation at height δ>0 has compact support in Ω and
converges in H¹ as δ decreases to zero. This also allows the use of
the weak eigenfunction equations with zero-boundary test functions
without a regularity assumption on ∂Ω. For δ>0 test the equation for
f with h²/(f+δ), and test the equation for h with h. Subtraction gives

```text
∫_Ω |∇h − h ∇f/(f+δ)|² = λ ∫_Ω δ h²/(f+δ).
```

The test h²/(f+δ) lies in H₀¹(Ω) by boundedness and the Sobolev
product and chain rules. The right side tends to zero by dominated
convergence. Fatou's lemma gives ∇(h/f)=0 on Ω, so h = c f there for
some c>0. Analyticity gives the same equality on the whole group.
The adjoint orbit of any nonzero vector spans V, so
ℓ(Ad_g(v−cu))=0 for every g implies v=cu. The two B-unit norms then
give c=1, contradicting distinctness.

This is a written proof route. Formalization still needs the invariant
metric and Casimir calculation, the weak integration argument on a
nodal domain, and analytic continuation for adjoint coefficients.
