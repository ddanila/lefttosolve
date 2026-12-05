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

## Chart curves and local orbit spans

There is a way to avoid a Lie group exponential map in the formalization.
For each Lie algebra vector Y, choose a smooth curve c_Y through the
identity with velocity Y by pulling back a straight line in a chart.
Define D_Y F(g) by differentiating F(g c_Y(t)) at zero. The result
depends only on Y. Let A_Y be the derivative of Ad at the identity
in direction Y. The homomorphism rule for Ad gives
`D_Y(ℓ(Ad_g z)) = ℓ(Ad_g A_Y z)`.
Applying the same first-derivative formula twice gives the second
derivative on coefficients. Right invariance of Haar gives the
integration formula using the chart curve in place of exp(tY). No
one-parameter subgroup property is used in those steps.

The continuation step also admits a finite-dimensional argument.
For an identity neighborhood U let W(U) be the real span of
{Ad_u z : u ∈ U}. Among all sufficiently small open identity
neighborhoods choose one U for which this span has minimum dimension.
For any smaller open identity neighborhood U′ the inclusion
W(U′) ⊆ W(U) is then equality. Choose open identity neighborhoods
U′ ⊆ U and V with V U′ ⊆ U. For v ∈ V,
Ad_v W(U) = Ad_v W(U′) ⊆ W(U). Invertibility and finite dimension
give equality. Its stabilizer is consequently an open subgroup of
the connected group, so all of G preserves W(U). If z≠0, adjoint
irreducibility forces W(U) to be the entire Lie algebra. The same
holds for the orbit span on any open patch g₀ U, by applying Ad_g₀.
Thus a matrix coefficient that vanishes on an open patch must
have z=0. Apply this directly to the local equation d = a s to
obtain the contradiction above, without analytic continuation.

## Irreducibility using local integral curves

For a smooth homomorphism ρ from G to the invertible operators on a
finite-dimensional space, a nonzero Y with dρ₁(Y)=0 produces a
nonconstant local curve in its kernel. Integrate the smooth
left-invariant vector field with value Y at the identity, starting at
the identity. Along the resulting curve γ the derivative of ρ ∘ γ
is ρ(γ(t)) dρ₁(Y) by the homomorphism rule, so ρ ∘ γ is constant.
Since γ′(0)=Y≠0, the kernel cannot be discrete. This uses a local
integral curve only.

Also, an automorphism f of the connected Lie group with df₁ equal
to the identity is the identity. For each member of a tangent basis,
choose a local integral curve of its left-invariant vector field
through the identity. Since f preserves each of these fields, local
uniqueness makes f fix each curve near zero. The product map of
these basis curves has invertible derivative at zero, with the
chosen basis as its columns. The inverse function theorem makes
the image contain a neighborhood of the identity. The fixed subgroup
of f therefore contains a neighborhood and equals G by connectedness.
Applying this to conjugation proves that the kernel of Ad is the
center. Since this center is discrete, the preceding paragraph gives
injectivity of the differential of Ad at the identity.

The antisymmetry needed for irreducibility can be read directly
from the group commutator. For chart curves a(t), b(s) of velocities
X,Y, take the mixed derivative at (0,0) of
`a(t)b(s)a(t)⁻¹b(s)⁻¹` in a chart at the identity. The derivative
in s at zero is Ad_(a(t))(Y) − Y, so the mixed derivative is A_X Y.
Swapping the curves inverts the commutator. The first derivatives
at the origin vanish and the derivative of inversion at the identity
is −id, so A_X Y = −A_Y X.

If I and J are complementary Ad-invariant subspaces, differentiation
makes both A-invariant. For X∈I and Y∈J, antisymmetry then simultaneously
places A_X Y in I and J, so it is zero. If J is nonzero, the action
of G on J is nontrivial. Otherwise A_Y would vanish on J for every
Y∈J, and it already vanishes on I by the cross-term calculation.
A nonzero Y∈J would contradict injectivity of the differential of
Ad. Thus the action on J has a proper closed normal kernel. If I is
also nonzero, any nonzero X∈I has zero derivative in this restricted
representation, again contradicting discreteness of the kernel.
This proves adjoint irreducibility without constructing closed
subgroups from Lie ideals.

## Coordinate formula for the commutator derivative and Casimir

One can calculate A without a separate identification of the tangent
Lie bracket. Use identity-centered chart coordinates, with local
multiplication M(a,b) and inversion j(a). Then M(a,0)=a and M(0,b)=b,
and dj(0)=−id by differentiating M(a,j(a))=0. Let
B(X,Y) = d²M(0,0)((X,0),(0,Y)). The pure second derivatives of M
vanish along the two coordinate axes, and symmetry gives the other
mixed derivative by swapping arguments.

The local conjugation map is C(a,b)=M(M(a,b),j(a)). At b=0 its
derivative in b is
`D₁M(a,j(a)) ∘ D₂M(a,0)`.
Both factors are the identity at a=0. Differentiating the first factor
in direction X and applying it to Y gives −B(Y,X): its only
contributing direction in the second variable of M is dj(0)X=−X.
Differentiating the second factor gives B(X,Y). Hence the exact
adjoint derivative is A_X Y = B(X,Y)−B(Y,X). The existing
`ContDiffAt.isSymmSndFDerivAt` supplies the needed second-derivative
symmetry on the coordinate product. The formulas use only ordinary
Fréchet derivatives after moving to the identity chart.

For the Casimir, the adjoint homomorphism rule and differentiating
conjugation give `Ad_g A_X Ad_g⁻¹ = A_(Ad_g X)`. The invariant
bilinear form gives skew symmetry of A_X by differentiating
`⟨Ad_g u, Ad_g v⟩ = ⟨u,v⟩` at the identity. Consequently
`T = Σᵢ A_(eᵢ)^2` is symmetric. It is basis-independent: for another
orthonormal basis f_i, write f_i=Σ_j q_{ji}e_j and expand the square.
The coefficient of A_(e_j) A_(e_k) is Σ_i q_{ji}q_{ki}, which is
1 if j=k and 0 otherwise. No commutation of the operators is needed
for this expansion. Since Ad_g sends an orthonormal basis to an
orthonormal basis, the covariance formula gives Ad_g T Ad_g⁻¹=T.
Every eigenspace is now invariant, and the real spectral theorem
and irreducibility make T a scalar. Pinned Mathlib supplies
`LinearMap.IsSymmetric.eigenvectorBasis` for the spectral step.

## Pinned library audit

Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` provides the
tangent Lie algebra and invariant vector fields in
`Geometry/Manifold/GroupLieAlgebra.lean`. It also provides
`MeasureTheory.integral_mul_right_eq_self` and
`hasDerivAt_integral_of_dominated_loc_of_deriv_le`. The latter can
justify integration of D_Y using a uniform derivative bound on a
compact parameter interval times G. An audit turned up no bundled
adjoint-to-tangent derivative formula or Casimir theorem in the
manifold Lie-group files. For the irreducibility route the pinned
library also supplies `exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless`
and `isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless`
in `Geometry/Manifold/IntegralCurve/ExistUnique.lean`. The manifold
chain rules, mixed commutator derivative, and Casimir calculation
remain Lean work.

## Checked Lean groundwork

[mo-157178.lean](../../proofs/mo-157178.lean) checks the identity, multiplication and
inverse composition laws for the exact registered `adjoint`. It
imports the pinned statement compiled as `OMAStatements.S_mo_157178`,
as in a checker workspace. The three proofs passed Lean 4.33.1 with
the pinned Mathlib under `scripts/capped.sh`. Their axiom lists contain
only `propext`, `Classical.choice` and `Quot.sound`.

The same file checks that the exact adjoint depends smoothly on the
group element. Apply `ContMDiffAt.mfderiv` to joint conjugation with
its second argument fixed at the identity. Both tangent base points
are constant, so the coordinate changes in that lemma are identities.

Lean also checks the derivative at the identity, its covariance under
conjugation, and its left-translate formula. Both formula proofs use
the representation law and the manifold chain rule. Their axiom
lists contain only `propext`, `Classical.choice` and `Quot.sound`.

Lean checks multiplication and inversion at the identity and both partial
derivatives of the commutator on the identity axes. For the commutator
`C(g,h)=g*h*g⁻¹*h⁻¹`, these are `Ad_g X − X` in the second variable
at h=1 and `X − Ad_h X` in the first at g=1. The mixed-derivative comparison is an alternative to the integral-curve proof below.

Lean checks antisymmetry by a route through global integral curves.
Left translation extends one local solution to every starting point
with the same lifetime. Mathlib's uniform-time theorem then provides
a global solution through the identity. Uniqueness gives its addition
law, so conjugation by any point of the curve fixes the curve. Taking
the derivative at zero shows that the adjoint along the curve fixes
its initial vector X. Differentiating once more gives A_X X=0, and
polarization gives A_X Y=−A_Y X. This avoids comparing Hessians in
coordinates. The registered finite-dimensional real model is complete,
as required by the integral-curve existence theorem.

Lean now also checks that a smooth operator-valued representation with
a discrete identity fiber has injective differential at the identity.
If its differential kills X, the representation is constant along the
invariant curve with initial vector X. Discreteness forces that curve
to be constant near zero, hence X=0. A separate checked lemma shows that
a smooth group endomorphism fixes any invariant curve whose initial
vector its differential fixes. The adjoint kernel identification follows by a shorter checked route.
For an endomorphism φ with identity differential, the map
`d(g)=φ(g)g⁻¹` has zero differential at the identity. The rule
`d(gh)=φ(g)d(h)g⁻¹` transports this vanishing to each g.
The chart proof that zero derivative gives local constancy makes
the equalizer of φ and the identity open. Its being an open subgroup
makes it closed, so connectedness makes it the whole group.
Applying this to conjugation identifies the adjoint kernel with the
center. Under the registered simplicity hypothesis its center is
discrete, and Lean now checks injectivity of the infinitesimal adjoint.

The invariant positive form is checked in Lean. Average the input
bilinear form against inverse Haar measure, which is finite on the
compact group and invariant under right multiplication. The averaged
form remains symmetric and positive definite. Lean also checks that
the orthogonal complement for this form is an invariant complement
of each invariant subspace. This uses the finite-dimensional
bilinear-form orthogonality theorems with the original model-space
norm still available.

For an invariant W, Lean checks that the restricted adjoint is smooth
by writing it as inclusion into the ambient space, the exact adjoint,
and a fixed continuous linear projection back to W. Lean verifies the
representation laws and the derivative formula on each vector of W.
The normal closed kernel then gives a checked dichotomy under the
registered simplicity hypothesis: the derivative is injective or the
restriction acts trivially.

Lean now proves adjoint irreducibility. Given a proper nonzero invariant
subspace W, antisymmetry makes the infinitesimal cross terms between W
and its invariant orthogonal complement vanish. The kernel dichotomy
then makes the restricted action on the complement trivial. Its
nonzero vectors would lie in the kernel of the infinitesimal adjoint,
contradicting injectivity. Lean also constructs a normalized basis for
the invariant form by rescaling an orthogonal basis with the positive
square roots of the diagonal entries.

Lean verifies skew symmetry by differentiating invariance of the form
along an invariant integral curve. It also checks that the Casimir is
symmetric, independent of the normalized basis, and equivariant under
the adjoint action. The matrix spectral step is also checked. The normalized basis gives
a real symmetric matrix. If it is nonzero, a nonzero matrix eigenvector
gives a nonzero invariant eigenspace. Irreducibility makes that
eigenspace the entire model space, so the Casimir is scalar. Lean verifies integration by parts for smooth real functions against
finite right-invariant Haar measure. Right translation by the global
integral curve preserves the integral. Compactness bounds the derivative
uniformly, so dominated differentiation gives zero integral for the
invariant derivative. Applying this to a product yields the formula
with the sign reversed when the derivative moves to the other factor.
Lean checks that differentiating a matrix coefficient along the field
generated by X replaces its input vector by the infinitesimal adjoint
of X applied to that vector. Summing the second derivatives accordingly
applies the Casimir to the input vector. Lean also verifies the integral
eigenvalue equation against every smooth test function. Both the
regularized test derivative and the resulting integrated square
identity above now pass Lean. For the left-hand limit, the quotient
factor is bounded by one and tends to d/s, with value zero on the
zero set of s. Lean checks the pointwise bounds and applies dominated
convergence to both sides. The limiting squared-gradient integral is
zero. Lean turns this into almost-everywhere vanishing and then
multiplies through by s to obtain a continuous equality on the whole
group. Positivity on nonempty open sets gives the pointwise identity.
The quotient rule and the transported basis give zero differential
for d/s where s is nonzero. The chart argument makes the ratio locally
constant. A minimum-dimension orbit span has an open stabilizer and
is therefore invariant under the connected group. Irreducibility
makes the span full for a nonzero vector. This turns the local
coefficient identity into a vector identity, and equal unit norms
contradict its proportionality unless the two vectors coincide.

The official checker accepted Git blob `f1d49dffb78e102f259bfcdae84b924b1aada39f`
with only `propext`, `Classical.choice`, and `Quot.sound`.
The site queued the exact checked file on 5 December 2026 at 05:26 UTC.
[Receipt 34678](https://lefttosolve.com/r/34678)
