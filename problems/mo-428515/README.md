# MO 428515 — Finite covers by positive equations

[Exact registered statement](sources/statement.lean) · [MathOverflow question](https://mathoverflow.net/questions/428515/the-smallest-cardinality-of-a-cover-of-a-group-by-algebraic-sets)

A candidate counterexample must have a finite cover by positive one-variable
equations and must have no global positive equation with coefficients.
The following arguments exclude FC groups and virtually abelian groups.

## FC groups have bounded exponent under a finite cover

Write the cover as wᵢ(x) = bᵢ for 1 ≤ i ≤ r, with positive degrees dᵢ.
In an FC group every element has finitely many conjugates, so the common
centralizer C of the finitely many coefficients has finite index. On C the
i-th equation has the form xᵈⁱ = cᵢ for a fixed cᵢ.

For any x ∈ C, color x⁰ through xʳ by a covering equation, choosing one
in case of a tie. Two powers xʲ and xᵏ, j < k, have the same color i.
It follows that x to the power (k − j)dᵢ is the identity. Thus C has
exponent dividing r! times the least common multiple of the dᵢ. If m
is the index of C, every x ∈ G has xᵐ! ∈ C by the action on the cosets.
Multiplying the two bounds gives a global power identity for G. The
argument also applies when just the coefficients of some finite cover
have finite conjugacy classes in G.

## Virtually abelian groups have a global positive equation

Take an abelian normal subgroup H of finite index by passing to the
core of an abelian finite-index subgroup. For each defining word wᵢ,
the map h ↦ wᵢ(h)wᵢ(1)⁻¹ on H is a homomorphism H → H. Moving
the coefficients to the right writes it as a product of conjugates
of h by successive coefficient prefixes. Normality keeps the factors
in H and commutativity makes the product a homomorphism.

Each nonempty solution set restricted to H is consequently a coset of
the corresponding kernel. Since finitely many such cosets cover H,
one of their kernels K has finite index by the finite coset-cover
theorem. For that word wᵢ, every k ∈ K satisfies wᵢ(k) = wᵢ(1).
The subgroup K has finite index s in G, so xˢ! belongs to K for every
x ∈ G. The equation wᵢ(xˢ!) = wᵢ(1) is a global positive equation.

## Lifting through a bounded-exponent commutator subgroup

More generally, let H be a finite-index normal subgroup with commutator
subgroup N = [H,H] of exponent dividing e. The subgroup N is normal in G.
Restrict the original cover to H and project the equations to G/N.
The images of the original solution sets are contained in the projected
solution sets, so the latter cover H/N. In G/N the latter is abelian and
normal. Apply the same coset-kernel argument there, only on H/N. The
preimage K of the selected kernel has finite index s in G, and for all
k ∈ K the word wᵢ(k)wᵢ(1)⁻¹ belongs to N. Thus
`(wᵢ(x^(s!)) wᵢ(1)⁻¹)^e = 1` is a global positive equation in G. The
inverse in its expression is the inverse of a fixed coefficient, which
is allowed in the definition.

## Lifting along normal series

Suppose N ≤ H are normal in G and H/N is residually finite or abelian.
There is a positive polynomial q with coefficients in G which maps H
into N. To prove this, restrict the given cover to H and project to
G/N. It suffices to find a projected positive polynomial whose values
on H/N are all the identity. Write B = H/N.

For each projected equation wᵢ(z) = bᵢ on B, move its coefficients to
the right. This gives
`wᵢ(z) wᵢ(1)⁻¹ = α₁(z) ⋯ α_d(z)`
for automorphisms αⱼ of B induced by successive coefficient prefixes.
Discard an equation if its normalized right side lies outside B. The
remaining equations still cover B.

- If B is abelian, their left sides are homomorphisms B → B. The
  finite coset-cover argument above supplies a kernel of finite index.
  Precomposing the corresponding normalized left side with a power
  into that kernel gives the required identity on B.
- If B is residually finite, embed it densely in its profinite
  completion. Each automorphism extends continuously, since it
  permutes the finite-index normal subgroups defining the topology.
  The extended solution sets are closed and their finite union
  contains the dense image of B. By the Baire theorem, one solution
  set contains a coset of an open normal subgroup U. Choose a coset
  representative a in B, and let d be the index of U. For every
  z ∈ B, the element azᵈ lies in that coset. Substitution of azᵈ in
  the corresponding equation and multiplication by the inverse of
  its fixed right side give the desired projected positive polynomial.

Lift the coefficients of the projected polynomial to G. Its values
on H belong to N, and every substitution used here keeps at least one
positive occurrence of the variable.

Now let G = H₀ ≥ H₁ ≥ ⋯ ≥ H_t = 1 be a finite series of subgroups
normal in G, with each factor abelian, residually finite, or of bounded
exponent. For the last type of factor, a power polynomial alone maps
H_j into H_(j+1). For the other types use the construction above, always
using the original cover with coefficients in G. Composing the
polynomials gives a single global positive equation in G. In particular
this excludes every virtually solvable group, using the core of a
finite-index solvable subgroup and its derived series.

It also excludes every virtually FC group. Take a normal FC subgroup
H of finite index. The action of H on all its finite conjugacy classes
gives homomorphisms to finite permutation groups whose kernels
intersect in Z(H). Thus H/Z(H) is residually finite. The series
G ≥ H ≥ Z(H) ≥ 1 is normal in G and has finite, residually finite,
and abelian factors. This handles arbitrarily large orders in [H,H].

## Covers by quadratic equations

A positive word of degree two is equivalent to an equation
`(x bᵢ)² = cᵢ` after multiplying by fixed coefficients. Suppose r such
equations cover G. Set D = r!. For every x ∈ G, color the r + 1 powers
1, x, …, xʳ by covering equations. Two powers xʲ and xᵏ, j < k, have
the same color i. Put z = xʲbᵢ and v = xᵏ⁻ʲ, so (vz)² = z². Cancelling gives z v z⁻¹ = v⁻¹. Since xʲ commutes
with v, bᵢ also conjugates v to its inverse. Taking the power
D/(k − j) yields
`bᵢ xᴰ bᵢ⁻¹ = x⁻ᴰ`.

Thus a quadratic cover with constants on the right yields a cover with
the same r conjugators by normalized equations
`xᴰ bᵢ xᴰ bᵢ⁻¹ = 1`. The degree is bounded by 2r! independently of G.
This still gives a disjunction. To obtain a global positive identity
one needs a way to join the equations or show that one suffices.

There is also a result for a cover by two quadratics in a finitely
generated group. The original cover is a union of two right translates
of square-root sets. Invert all elements to make these left translates,
and translate once so that the first has translating element 1.
Then G is covered by the union of the inverse image of a finite set
under squaring and one of its left translates. Proposition 4.4 of
Leemann and de la Salle implies that G is virtually abelian, so the
coset-kernel argument above provides a single global positive equation.
[Cayley graphs with few automorphisms](https://ahl.centre-mersenne.org/item/10.5802/ahl.118.pdf)

## A countable witness suffices

If a group satisfies the registered claim, start with the subgroup
generated by the finite set of coefficients and right sides of its
cover. Given a countable subgroup Hⱼ constructed so far, list every
positive word equation with coefficients and right side in Hⱼ. For
each choose an element of the ambient group violating it, and
adjoin these elements to form H_(j+1). The ascending union is
countable and each equation over it is violated at some stage. The
original finite cover restricts to the union, with its coefficients
and right sides already included. This reduces an existence search
to countable groups while retaining the exact quantifiers of the claim.

## Joining quadratic covers when the conjugations commute

Let α₁, …, αᵣ be the conjugations from a quadratic cover, and put
D = r!. Suppose these automorphisms commute on the subgroup generated
by all D-th powers. This subgroup is characteristic, so it is preserved
by each αᵢ. Pairwise central commutators of the conjugating coefficients
are one sufficient condition.

Define the positive polynomial Pᵢ by
`Pᵢ(z) = z αᵢ(z) αᵢ(z) z`.
If αᵢ inverts z, then Pᵢ(z) = 1. If β commutes with αᵢ on the subgroup
and inverts z, then β inverts αᵢ(z) as well. Applying β to Pᵢ(z) therefore
inverts each of its four factors. Because the sequence of factors is a
palindrome, the result equals Pᵢ(z)⁻¹. Each Pᵢ also fixes 1.

Start with z = xᴰ and apply P₁, …, Pᵣ in order. Some αⱼ inverts the
initial z, so it continues to invert each intermediate value up to
stage j. Stage j sends that value to 1, and all later stages leave it
there. The last stage may use the shorter norm zαᵣ(z), since it only
needs to fix 1 and kill the elements αᵣ inverts. Expanding the
composition gives a single positive equation of degree 2 · 4^(r−1) · r!.
This bound is independent of the group and any normal series. The
argument leaves open how to combine a cover with noncommuting
conjugations on the subgroup of D-th powers.

## Joining higher-degree covers with a finite conjugation action

Suppose the conjugations by the coefficient prefixes of all covering
words generate a finite automorphism group Γ. For x ∈ G let H(x) be
the subgroup generated by the Γ-orbit of x. If all H(x) are solvable
of derived length at most a fixed l, the cover yields one global
positive equation. The automorphisms in Γ may fail to commute, and
the argument applies to covering words of arbitrary positive degree.

Write r for the number of equations and dᵢ for their degrees. Let
D = r! and E = D · lcm(d₁, …, dᵣ). Fix x and let A be any member
of the derived series of H(x). It is Γ-invariant. For z ∈ A, color
1, z, …, zʳ by the original equations. If zʲ and zᵏ, j < k, have
the same color i, their normalized word values are equal in A.
In A/[A,A], with additive notation, this gives
`(k − j) Σ_a α_a([z]) = 0`,
where the sum is over the dᵢ coefficient-prefix automorphisms for
word i. Multiplying by D/(k − j), and then applying the sum of all
automorphisms in Γ, gives
`D dᵢ Σ_(γ∈Γ) γ([z]) = 0`.
Indeed right multiplication by any α_a just permutes Γ. As D dᵢ
divides E, the positive polynomial
`P(z) = (∏_(γ∈Γ) γ(z))^E`
maps A into [A,A]. Choose one fixed order for the product. Each γ is
an inner automorphism, so P uses only positive occurrences of z and
fixed coefficients from G.

The l-fold composition of P sends every x to the identity, by applying
it successively to the derived series of H(x). If l = 0, the group is
trivial and x = 1 already serves. In particular, when every orbit
generates an abelian subgroup, one application suffices with degree
|Γ| · E. The general question still allows infinite actions and orbit
subgroups of unbounded derived length.

## Compact completions and maximally almost periodic groups

The residual-finiteness factor in the normal-series argument can be replaced
by maximal almost periodicity. This means finite-dimensional unitary
representations separate the elements of the factor B. Form its compact
completion K by taking the closure of the diagonal embedding into the
product of the unitary images of all those representations. Automorphisms
of B act continuously on K by permuting the representation coordinates.
The normalized cover by products of automorphic images therefore extends
to a finite closed cover of K.

By Baire, one equation holds on a nonempty open subset. Choose an open
cylinder inside it, of the form pi_0^(-1)(V), with pi_0 a finite-coordinate
projection onto a compact Lie quotient K_0 and V contained in a single
component C of K_0. For any further representation rho, consider the
combined compact Lie image of K under pi_0, rho, and the compositions
rho with all the automorphisms in that equation. The equation after
applying rho is real analytic on this combined image. Every connected
component lying over C maps onto C, since a surjection of compact Lie
groups maps the identity component onto the identity component. Each such
component meets the cylinder in a nonempty open subset, so the analytic
equation holds on all of it. Varying rho shows that the original equation
holds on all of pi_0^(-1)(C).

That preimage is a coset of an open finite-index normal subgroup. A
representative lies in B by density. The substitution by that
representative times a power into the normal subgroup then gives the
required positive polynomial on B, exactly as for profinite factors.
This proves the claim for every compact Hausdorff group as well, using
[Peter–Weyl separation](https://openmaths.org/courses/representations-of-compact-groups/reader/courses/representations-of-compact-groups/matrix-coefficients-and-the-peter-weyl-theorem.html).
No finite orbit assumption on the coefficient automorphisms is used.

## Closure under arbitrary direct products

Say a group has the cover property if every finite cover by positive
equations gives a global positive equation. Arbitrary direct products
of groups with this property also have it.

Suppose a product is covered by finitely many equations, indexed by I.
Let B_i be the set of coordinates where equation i fails to be an identity.
If one could match every i to a distinct coordinate in B_i, choosing one
violating value at each matched coordinate would violate the whole cover.
By Hall's theorem there is a nonempty subset J of equations for which
the union C of their bad coordinates has size less than |J|. Choose J
with maximum deficiency |J|-|C| among subsets with finite bad union.
For any subset of the other equations, their bad coordinates outside C
are at least as numerous as that subset, by maximality of the deficiency.
Hall therefore matches all other equations to distinct bad coordinates
outside C. Fix values there that violate those equations.

The cover now restricts to the finite subproduct on C using only the
equations indexed by J. All those equations are identities on the
complementary subproduct. Each individual factor in C has a finite cover
by projection, and therefore has a global positive equation by assumption.
The finite subproduct on C has a global positive equation by composition:
lift an equation on one factor to map into the kernel of that projection,
and apply the polynomial for the remaining factors. The complementary
subproduct has a global equation from any member of J. Composing once
more gives a global equation on the full product. This argument uses
the ability to project the coefficients to each direct factor. It
does not establish closure under arbitrary extensions when the kernel
only has the ordinary cover property and the restricted coefficients
act by outside automorphisms.

## Subdirect products with independent coordinate subgroups

Let H be a subdirect subgroup of a product of groups G_j. Write N_j
for its intersection with the embedded j-th factor, identifying that
intersection with a subgroup of G_j. Each N_j is normal in G_j by
surjectivity of the j-th projection of H. The subgroup
K = H ∩ ∏ N_j contains every finitely supported tuple of elements of
the N_j. Assume H/K has finite exponent e.

Assume also that each N_j has the relative cover property for
conjugation by G_j. This means a finite cover of N_j by equations
in products of G_j-conjugates of the variable, with right-hand sides
in N_j, yields a nonempty product of G_j-conjugates that is identically
1 on N_j. For example, each N_j can independently be maximally almost
periodic, have bounded exponent, or already satisfy a global positive
equation. The exponents in this assumption need no common bound.

Restrict a positive cover of H to K and discard equations with empty
intersection. Write each retained equation as P_i(x) = b_i by moving
its constant value at 1 to the right. Then P_i is a nonempty product
of conjugates by elements of H, and b_i belongs to K because K is
normal in H and the restricted equation has a solution. Define bad
coordinates using these equations on N_j. Any finite assignment of
coordinates in the N_j extends to a member of K by filling the other
coordinates with 1. This suffices for both Hall matchings in the
direct-product argument. In particular, after fixing finitely many
violations outside the finite bad union C, arbitrary values on C
still extend to K, so the retained equations indexed by J really cover
the entire finite product on C. If C is empty, the subsequent
composition over C is empty.

Choose an equation i in J. The polynomial P_i(x)b_i^(-1) maps K
into elements supported on C. For each j in C, projecting the finite
cover to N_j gives a relative cover, so choose a product of conjugates
that is identically 1 on N_j. Lift its conjugators from G_j to H
by surjectivity. The lifted polynomial maps K to K and preserves
every coordinate already equal to 1. Composing all these lifted
polynomials after P_i(x)b_i^(-1) kills the remaining coordinates.
Replacing x by x^e gives a global positive equation on H.

Two special cases follow. A subgroup between the restricted and
unrestricted direct products inherits the ordinary cover property
from the individual factors, since then N_j = G_j and the relative
property uses only inner conjugation. Also, if H has finite index d
in the full product, every G_j/N_j has exponent dividing d! by the
coset action of the full product. Thus H/K has exponent dividing d!,
and the relative hypotheses above suffice. In a general subdirect
product the quotient can have unbounded exponent and the independent
coordinate subgroups can even be trivial, as in an infinite diagonal.

## Normal factors with permuted coordinates

The lifting argument applies to a normal factor B = H/N that is a
full or restricted direct product of groups G_j, where each G_j
is maximally almost periodic or has bounded exponent, and ambient
conjugation permutes the embedded coordinate subgroups. The conjugation
action may have infinite orbits. In the full product assume the action
is given coordinatewise by the resulting isomorphisms and permutations.
For the restricted product this follows from the fact that its
coordinate subgroups generate it.

Partition the coordinates into orbits under the ambient conjugation
action. For an orbit O, take its full or restricted subproduct B_O,
according to the type of B. The B_O are invariant under conjugation.
Within O all the coordinate groups are isomorphic. Thus B_O either
has bounded exponent, with the exponent of any of its coordinate
groups, or is maximally almost periodic, since a coordinate projection
followed by a unitary representation can separate any nonidentity
tuple from the identity. Exponents may vary across the orbits.

Restrict the original cover to H and project to B as in the
normal-series argument. Each normalized equation splits into equations
on the B_O. An arbitrary tuple of values on finitely many orbits can
be realized in B by taking 1 on every other orbit. This also holds
for a restricted product, since each chosen orbit value itself has
finite support. Apply the two Hall matchings with orbits as the
coordinates. They give a nonempty family J of equations which are
identities off a finite set of orbits C and which cover the finite
subproduct on C. For each orbit in C, its projected cover yields a
relative positive polynomial by the maximally almost periodic
argument or by taking an exponent power. In the first case the
polynomial uses conjugators from the ambient group and constants
from B_O. Embed those constants into B and lift to H. Normalize the
lifted polynomial by its value at 1. Its value on the selected orbit
is still 1, and it preserves all other orbit coordinates already
equal to 1, since conjugation preserves the orbits and the normalized
constant is 1. Apply these polynomials after x ↦ P_i(x)b_i^(-1) for any equation i
in J. The resulting positive polynomial takes H
into N.

Consequently, a finite normal series may include factors of this
form. In particular, for either the full-base or restricted-base
wreath product with a maximally almost periodic or bounded-exponent
base group and an acting group admitting such a finite normal series,
the corresponding lifted series in the wreath product works whenever
its factors have the required ambient action. For an acting group
that is itself maximally almost periodic or of bounded exponent,
the base and acting-group quotient alone give the two required
factors.

## Dense intermediate bases

The same relative lifting works when B = H/N is any subgroup dense
in the full direct product with the product of the discrete coordinate
topologies, provided the ambient action extends by the same coordinate
permutations and isomorphisms. In particular, every invariant
intermediate subgroup containing the restricted direct product is
dense in this topology. The quotient of such a subgroup by the
restricted product can have arbitrary exponent.

After restricting the cover to B and normalizing, use the same
conjugation orbits in the full product. The equations extend
continuously to that product because each output coordinate depends
on finitely many input coordinates. Their solution sets are closed,
and their finite union contains B, so the union covers the full
product. Apply the Hall argument there to obtain J and the finite
set of orbits C. The identity of any equation i in J outside C
holds on B as well, so P_i(x)b_i^(-1) maps B to elements supported
on C.

For each O in C, run the relative argument on the projection of B
to O. It has a cover by projecting the original cover, and is
invariant under the induced conjugations. This projected subgroup
is maximally almost periodic when the coordinate groups in O are,
and has bounded exponent when they have bounded exponent. In the
first case any constants arising in the relative polynomial can
be lifted to B by the definition of the image. Normalize the lift
by its value at 1. Its value on O is still 1 and every orbit
coordinate already equal to 1 remains so. Composing with these
lifts kills the finite set C. This uses density to find C, and
surjectivity onto each projected image to lift the constants.
It does not require independent choices of entire orbit tuples
in B.

More generally, any subdirect B whose projections onto finite
sets of coordinates are surjective meets this density hypothesis,
including groups that omit the finite-support subgroup.

## Subgroups of products of bounded-exponent factors

For bounded-exponent coordinate groups, a closure argument treats
arbitrary dependencies between coordinates. First let B be countable
and embedded in a product of discrete bounded-exponent groups.
Suppose the automorphisms used in the normalized cover come from a
countable group of coordinate permutations and isomorphisms preserving
B. Choose a separating set of coordinates by choosing one detecting
coordinate for each nonidentity element of B. Close the set under
that countable group of permutations. The resulting countable set
still gives an injective embedding of B and retains the action.

In the resulting countable product, take the closure L of B.
It is completely metrizable as a closed subspace of a countable
product of complete discrete metric spaces. The normalized equations
give a finite closed cover of L by continuity and density. Baire
gives an equation that holds on an open cylinder relative to L. Pick
a representative a from B in that cylinder and let F be the finite
set of coordinates defining it. If e is a common multiple of the
exponents on F, then for every x in B, the element ax^e agrees with a
on F. Substitution in the equation gives a relative positive
polynomial that is identically 1 on B, with no need for a common
exponent across all coordinates.

This also handles a countable B embedded in a mixed product as in
the preceding section, even when B is nondense. Separate the
coordinates into the maximally almost periodic groups and the rest.
The action preserves both sets because maximal almost periodicity is
invariant under isomorphism. The projection of B onto the first set
is maximally almost periodic. Its kernel embeds in the product of
the remaining bounded-exponent groups. The relative lifting
argument on the projection, followed by the closure argument on
the kernel, yields a relative positive polynomial on B. In both
steps the relevant cover comes from the original cover by
restriction and projection.

For the global cover-to-identity conclusion, countability costs no
generality. If an ambient group G with a finite normal series of
these factors were a counterexample, take the countable witness
subgroup constructed above and intersect the series with it. Each
resulting factor embeds in the corresponding original factor, the
induced ambient action is countable, and its coordinate
permutations still act on the original product. Apply the previous
two arguments at each stage of the intersected series. Composing
gives a global positive identity on the witness subgroup, a
contradiction. Thus the finite normal series criterion allows
arbitrary subgroups of the mixed products with the specified
coordinate action, without any density or subdirectness requirement.

## Characteristic quotients remove the action hypothesis

Say B is residually of bounded exponent if for every nonidentity
element there is a homomorphism to a bounded-exponent group that
detects it. This is equivalent to embedding in a product of groups
of bounded exponent, with bounds allowed to vary. For positive
integers n, define V_n to be the subgroup generated by all n!-th
powers in B. It is characteristic, B/V_n has exponent dividing n!,
and V_(n+1) is contained in V_n. Every map from B to a group of
exponent e kills V_n once e divides n!. Consequently the intersection
of the V_n is trivial.

Embed B in the product of the discrete groups B/V_n and take its
closure. This product is countable in its index set regardless of
the cardinality of B. Every automorphism of B acts on every
individual quotient, and therefore extends to the closure. The
previous Baire proof now applies directly to any finite cover by
equations in products of automorphic images, with arbitrary
automorphisms of B. In particular a nonempty open cylinder contained
in the solution set of one equation contains a coset of the kernel
of a single projection on B. If that projection is to B/V_n, then
the substitution x ↦ ax^(n!) for a representative a in B stays
inside the coset, producing a relative positive identity.

Now suppose B embeds in an arbitrary product of maximally almost
periodic and bounded-exponent groups. Define R to be the
intersection of the kernels of all finite-dimensional unitary
representations of B. The subgroup R is characteristic and B/R
is maximally almost periodic. Every projection of B into a
maximally almost periodic coordinate group kills R, because the
unitary representations of that coordinate separate points.
Hence R embeds in the product of the bounded-exponent coordinates.
Apply the relative lifting first to B/R and then to R. All
automorphisms preserve R, so this works with arbitrary ambient
conjugation on B.

Thus each factor in the finite normal series criterion may be an
arbitrary subgroup of such a mixed product, without any requirement
on how conjugation acts on the original coordinates. This proof
also removes the countability restriction on the ambient group
and the factor.

## Separation by invariant quotients with the relative cover property

A power is only one way to enter the open coset in the closure
argument. Suppose B has a separating family of normal subgroups
invariant under a group A of automorphisms, and each quotient has
the relative cover property for the induced action. If the family
is countable, then B has the relative cover property for A. For
arbitrary families the same conclusion holds when the quotient
property is inherited by invariant subgroups. There is no uniform bound on the
complexity of the quotients needed for this implication.

First take a countable separating family. Embed B into the product of
the discrete quotients and extend the finite normalized cover to the
closure, as above. The action extends coordinatewise because the
kernels are invariant individually. Baire supplies an equation on an
open cylinder, specified by finitely many quotient coordinates.
Choose a point a in B in that cylinder. On each of the selected
quotients the projections of the original equations give a finite
cover. Use the relative cover property there and lift the resulting
positive polynomial to B, lifting constants and using the original
automorphisms. Normalize each lift by its value at 1. Its value
in the selected quotient is still 1, and its value in any quotient
where the input was 1 is also 1, since all kernels are invariant.
Compose these finitely many lifts to obtain a polynomial T with
values in the intersection of the selected kernels. Substituting
a T(x) into the equation from Baire keeps the input inside the
cylinder and produces the claimed identity on B.

For an arbitrary separating family, a counterexample to the relative
statement can be taken to be countable. Restrict A to the subgroup
generated by the finitely many automorphisms in the cover. Start
with the right sides of the equations, and iteratively take the
invariant subgroup generated by the current elements and one
violating input for each normalized positive polynomial in the
countable action, allowing constants and right sides from the current
subgroup. This produces a countable invariant subgroup D with the
cover and no relative identity. In using this reduction, the quotient
hypothesis must hold on the images of D. In particular it suffices
that each original quotient admit a finite series of subgroups
invariant under its induced action and normal in the quotient, with
factors embedding in mixed products of maximally almost periodic
and bounded-exponent groups. The image of D inherits such a series
by intersection, with its factors embedding in the original factors.
Choose one detecting quotient for each nonidentity element of D.
The countable-family proof now contradicts the choice of D.

In particular, groups with trivial intersection of their finite
derived series terms have the relative property for arbitrary
automorphisms. Use the characteristic quotients by the derived
terms, which are solvable but whose derived lengths need not have
a common bound. More generally, whenever the separating quotients
and all their invariant subgroups have the relative property, the
argument needs only individual invariance of their kernels under
the automorphisms in the cover.

## Separation by quotients with arbitrary finite series

Let C be the class of subgroups of mixed products of maximally
almost periodic and bounded-exponent groups. It is closed under
subgroups and arbitrary products. For a group X let R(X) be the
intersection of all normal subgroups with quotient in C. Then
X/R(X) is in C, by its embedding in the product of those quotients.
The subgroup R(X) is characteristic. Moreover, a homomorphism
f from X to Y maps R(X) into R(Y), since the composite into
Y/R(Y) has image in C. Write R^n(X) for n iterations of R.

If X has a finite normal series of length n with factors in C,
then R^n(X) = 1. In fact, R(X) lies in the first proper term
because the quotient by that term is in C. Iterating this
reasoning down the given series works by functoriality applied
to the inclusions into each term. Conversely, when R^n(X) = 1,
the iterated R series is characteristic with factors in C.
This replaces a possibly noninvariant series by an invariant one.

Suppose B is separated by homomorphisms to groups which admit
such finite series, possibly of unbounded length. If a
homomorphism detects x and its target has series length n,
then x is outside R^n(B) by functoriality. Thus the R^n(B)
have trivial intersection. For each n the quotient B/R^n(B)
has a finite normal series with factors in C, obtained by
projecting the first n terms. Its own iterated R series is
therefore characteristic and reaches 1. The preceding
invariant-quotient argument applies to the countable
separating family of kernels R^n(B) and gives the relative
cover property for arbitrary automorphisms of B.

In particular, no orbit bound on the kernels of the original
detecting homomorphisms is required. The characteristic family
replaces those kernels even if the original family is not
preserved as a set.

## Transfinite residual series and the stable term

Continue the series by setting R^0(B) = B, applying R at
successor stages, and taking intersections at limit stages.
Functoriality, hence characteristicity, holds at every stage
by transfinite induction. In particular, if R^α(B) = 1,
then R^α(D) = 1 for every subgroup D of B.

For every ordinal α, if R^α(B) = 1 then B has the relative
cover property for arbitrary automorphisms. At a successor
α = β + 1, the quotient by R^β(B) has a residual series
reaching 1 by β. To show this, project the original series
through stage β.
It is continuous up to β because the kernel R^β(B) is contained
in every term through β. Its successive factors are the original
C factors. Any continuous descending series with factors in C
contains the corresponding iterated residual terms, by
functoriality for inclusions at successors and by intersections
at limits. This proves the claimed bound for the quotient.
The residual subgroup R^β(B) belongs to C since its own
residual is trivial. Lifting a positive polynomial from the
quotient into the residual subgroup and composing with its
relative polynomial proves the successor case.

At a limit λ, the quotients by R^β(B), for β < λ, separate
points. Each quotient has residual series reaching 1 by β
by the same projected-series argument. So does every one of
its subgroups by functoriality. The inductive hypothesis gives
the relative cover property on each quotient and on the
invariant subgroups needed by the countable-witness reduction.
The invariant-quotient argument then gives the property on B.
Even when λ has uncountable cofinality, the witness subgroup
only requires countably many detecting quotient coordinates.

The descending series eventually stabilizes, since strict
drops remove distinct elements of B. If S is its stable term,
then R(S) = S and B/S has a residual series reaching 1, again
by projecting the series. Thus a relative cover of B always
admits a positive polynomial with values in S. If a cover has
no relative identity, its restriction to S must also have no
relative identity under the restricted ambient action. Otherwise
composition gives an identity on B. In particular, an ordinary
counterexample to MO 428515 would force a relative
counterexample on a nontrivial S with no nontrivial image in C.
The remaining action is conjugation by the ambient group on S.

## From a relative cover to an ordinary cover

Let A be a group of automorphisms of S containing Inn(S). Suppose
S has a finite cover by positive equations relative to A, with
no relative positive identity. The cover descends to S/Z(S)
with its induced action of A. If that quotient admitted a
relative positive identity, lifting the constants into S would
give a positive polynomial taking all of S into Z(S). On Z(S),
the original cover restricts to a finite relative cover.
The abelian case gives a relative positive polynomial that
vanishes on Z(S). Composing these two polynomials would give
the forbidden relative identity on S. Thus the quotient cover
also has no relative identity. This uses the cover on the center
and allows centers of arbitrary exponent.

Identify S/Z(S) with Inn(S) inside A. The induced action is
conjugation by A because for α in A and s in S one has
α inn(s) α^(-1) = inn(α(s)). The equations on Inn(S)
are consequently ordinary positive equations with coefficients
in A, restricted to Inn(S). Any ordinary positive identity on
A would restrict there to an identity relative to A. To see
this even when its coefficients lie outside Inn(S), normalize
by its value at 1. Its left side then becomes a nonempty
product of conjugates by elements of A.

If A/Inn(S) has bounded exponent e, precompose the finite cover
of Inn(S) with x ↦ x^e on A. This yields a finite ordinary
positive cover on A and A has no ordinary positive identity,
so A is an ordinary counterexample. More generally the same
argument works whenever A/Inn(S) has an ordinary positive
identity. Lift that polynomial and multiply by the inverse of its value
at 1 to obtain a positive polynomial
mapping A into Inn(S), then precompose the finite cover with it.

For the stable term of an ambient counterexample, take A to
be the image of the ambient conjugation action on that term.
It already contains the inner automorphisms. If its outer
image is finite or of bounded exponent, the resulting ordinary
counterexample A is a bounded-exponent extension of the
quotient of the stable term by its center. The relative reduction
still applies when the outer image has no global positive
identity, but this construction then supplies no covering
polynomial on A.

## Torsion-free locally nilpotent factors

For a torsion-free locally nilpotent group B, any finite relative
positive cover contains an equation that holds on all of B.
No bound on nilpotency classes or on the automorphism orbits is
needed.

Suppose each equation i has a witness x_i where it fails. For
integer t_1, ..., t_r substitute x = x_1^t_1 ⋯ x_r^t_r.
Take the subgroup generated by all the images of the finitely
many x_i under the finitely many automorphisms in the cover,
along with its right sides. This subgroup is finitely generated
torsion-free nilpotent, so it admits a faithful integral
unitriangular matrix representation by Jennings' theorem.
[Matrix embedding reference](https://arxiv.org/abs/1606.02247).

For a unitriangular matrix U = I + N, every entry of U^t is a
rational polynomial in the integer t by the finite binomial
expansion, also for negative t. Thus each matrix entry of each
substituted equation is a polynomial in the t_i. For equation
i, choose one entry of the difference from its right side
which is nonzero at the i-th standard basis vector. Such an
entry exists because that substitution gives x_i. The product
of the chosen polynomials is nonzero, but vanishes at every
integer vector by the cover, contradicting Zariski density of
the integer grid. Hence a cover equation holds on all of B.

In any locally nilpotent group, the torsion elements form a
characteristic subgroup T and B/T is torsion-free locally
nilpotent. Indeed two torsion elements lie in a finitely
generated nilpotent subgroup, whose torsion elements form a
finite subgroup, and if a power of x is torsion then so is x.
Thus the relative lifting works for locally nilpotent groups
with bounded-exponent torsion, and more generally whenever
T has the relative cover property for the restricted action.
Apply the polynomial from the quotient first, and then one
that kills T. In particular a torsion-free hypercentral kernel
can be factored out in the central reduction in a single step,
even at a limit in the upper central series. The argument
does not settle kernels with unrestricted torsion.

## Primary factors and the upper central layers

In a torsion locally nilpotent group the p-elements form
characteristic primary subgroups, and the group is their restricted
direct product. These statements can be checked in the finite
nilpotent subgroup generated by any given finite collection of
elements. Thus all coefficient automorphisms preserve the primary
factors. If each primary factor has the relative cover property
for the induced action, so does the torsion group. Apply the Hall
argument to the primary factors, giving a family J that covers a
finite head and holds identically on its complement. For each
primary factor in the head lift its relative positive identity
back to the full group, embedding its constants and keeping the
same automorphisms. Normalize each lift by its value at 1 so that
it preserves coordinates already equal to 1. Composing with an
equation in J first kills the tail and then kills the head.
Consequently any failure of the relative cover property on a
locally nilpotent group leads to a failure on one locally finite
p-group, by first passing to the torsion subgroup using the
torsion-free quotient argument.

There is also a uniform exponent constraint on fixed elements.
For a relative cover of r equations of positive degrees
d_1, ..., d_r, set E = r! lcm(d_1, ..., d_r). If x is fixed
by all automorphisms in the cover, its powers evaluate in
equation i as x^(k d_i). Among 1, x, ..., x^r, two powers
share a covering equation, so x^((k-l)d_i) = 1 for some i
and distinct k and l. Their difference in absolute value
divides r!, so x^E = 1.

For an ordinary cover of G, the same finite cover projects
to every quotient and its normalized automorphisms are inner,
so each quotient's center has exponent dividing the same E.
In particular, every layer of the upper central series has
exponent dividing E. By transfinite induction the entire
hypercentre consists of torsion elements whose orders have
prime divisors in E. At a successor, the E-th power of the
element is in the preceding term, and at a limit each element
belongs to some earlier term. This gives a finite set of
primary factors for the hypercentre of an ordinary covered
group. It does not bound the p-exponents at a limit, and the
bound on full central layers requires the action on those
layers to be trivial, as it is for ordinary covers of G.

## Degrees divisible by p in locally finite p-groups

In a finite p-group F, a positive word map with coefficients in F
and degree d coprime to p is a bijection. Normalize the word by its
value at 1. Induct on the order of F using a central subgroup C
of order p. The induced map on F/C is a bijection by induction;
on each fiber the map satisfies P(xc) = P(x)c^d. Raising to d
permutes C, so every target has exactly one preimage.

It follows that in a locally finite p-group each such ordinary
equation has exactly one solution. For existence take the finite
subgroup generated by the coefficients and target. For uniqueness
also include any two proposed solutions in the finite subgroup.
The same is true of relative equations when their automorphisms
generate a finite p-group A. For each of these finite-subgroup
arguments first close the generating set under A, and then use the
finite p-group given by the semidirect product with A. For targets
in its normal base the solution also lies in the base, because the induced normalized word map on the quotient A is a
bijection and sends 1 to 1.

In an infinite group, finitely many singleton solution sets can
be eliminated from a cover. Let F be their union and take an
element a outside the finite set F F^(-1), so aF is disjoint from F.
Use the equations other than those singletons along with their
left translates by a, obtained by substituting a^(-1)x. Outside F
the original remaining equations cover, and inside F the translated
ones cover. This preserves degrees and at most doubles the number
of remaining equations. For the relative version, normalize after
substitution using the original automorphisms and constants
from the group. When the initial action includes all inner
automorphisms these extra constants use only allowed conjugations.
In particular an infinite ordinary locally finite p-group with a
positive cover has a cover using only degrees divisible by p.

Finally, on a fixed p-element the repeated-power argument gives
an order bound of p^(max_i v_p(d_i) + floor(log_p r)), since the
difference between the two powers lies between 1 and r. This
applies on the upper central layers for ordinary covers. The
finite-group bijection argument gives no bound when every
degree is divisible by p.

## Contraction along the relative lower p-central series

Let A be the subgroup of the automorphism group generated by
the conjugations in a normalized positive cover of a locally
finite p-group B. Set L_0 = B and let L_(j+1) be generated
by the p-th powers in L_j and the elements x^(-1)α(x) with
x in L_j and α in A. In this definition also include
commutators with B, so each L_j is normal in B and invariant
under A. On L_j/L_(j+1) the action of A is trivial and the
exponent divides p. Therefore any normalized positive word of
degree divisible by p maps L_j into L_(j+1). If the series
reaches 1 in h steps, the h-fold iterate of any one such word
is a global identity. This statement concerns the normalized
left side, with the right side discarded for the iteration.

For any finite h, the polynomial constructed this way sends B
into L_h. If the intersection of the finite terms is trivial,
the cover gives an identity by the invariant-quotient argument,
even if the series has no finite terminal term. If the
intersection is nontrivial, that argument still gives a single
positive polynomial mapping into it, by working on the quotient.
On the intersection the original cover restricts to a homogeneous
or inhomogeneous relative cover, retaining exactly those equations
whose normalized right sides belong to the intersection.

There is also a finite-depth homogeneous restriction directly.
Choose h past the last depth at which any normalized right side
outside the intersection remains in L_h. Then at every deeper
finite depth only targets belonging to the intersection can occur.
In the quotient by the intersection these equations become
homogeneous on the image of L_h. This removes the inhomogeneous
targets at depth h without a bound on the depth at which arbitrary
inputs are annihilated.

For an ordinary cover of a locally finite p-group, the conjugators
generate a finite p-group H. For each x the normalized word can be
iterated in the finite p-group generated by H and x, whose own
lower p-central series terminates. Thus every such orbit reaches 1
in finitely many steps; a uniform bound cannot be inferred merely
from local finiteness. For example, on the Prüfer p-group the
normalized word x^p contracts every individual orbit and has no
uniform iterate. This example does not admit a finite ordinary
positive cover by the fixed-element exponent bound.

A separate reduction concerns the normal closure M of H in B.
In B/M the projected equations become equations in ordinary
powers, so the fixed-element bound makes B/M a bounded-exponent
group. If M has the relative cover property for conjugation by B,
a single exponent power followed by the relative identity on M
kills B. Thus all the unresolved cover behavior in this case
already occurs on the normal closure of a finite coefficient
subgroup under the original ambient action.

## Bounded normal closures of coefficient conjugators

The normal-closure reduction can use only the conjugators in
the normalized left sides. The normalized right sides need
not belong to their normal closure M. Indeed on B/M each
left side becomes x^d, with whatever right side its equation
has in the quotient. The fixed-element bound therefore
still gives exponent dividing E = r! lcm(d_1, ..., d_r).

If M has bounded exponent m, then B has exponent dividing
mE. It is enough that each of the finitely many conjugators
have a bounded-exponent normal closure. A finite product of
normal subgroups of bounded exponent has bounded exponent:
for two factors, take a power that annihilates the image in
the quotient by the first factor, then a power annihilating
the first factor. Iterate over the finitely many factors.
Thus an ordinary counterexample that is a locally finite
p-group must have a conjugator whose individual normal
closure has unbounded exponent.

In particular, no such counterexample has all its conjugators
in the finite terms of the upper central series. To see this,
take one shared finite term Z_c and let m be the least common
multiple of the orders of the conjugators. Their conjugates
generate M inside Z_c and all have orders dividing m. Since
Z_c is nilpotent of class at most c, so is M. A class-c
nilpotent group generated by elements of orders dividing m
has exponent dividing m^c. On its i-th lower central factor,
the simple commutators of generators generate, and the
commutator is multilinear modulo the next term, so those
generators of the factor all have order dividing m. Successive
m-th powers then move down the lower central series.
Consequently in this case the whole covered group has
exponent dividing E m^c. The same proof applies whenever M
has bounded nilpotency class, regardless of its position in
the upper central series.

Also, if all conjugators have finite conjugacy classes,
their normal closure is generated by a finite union of finite
classes and is finite by local finiteness. These conclusions
leave the case of conjugators with infinite conjugacy classes
and normal closures of unbounded class and exponent.

## Engel conditions on the conjugators

The bounded normal-closure criterion covers mixtures of left
2-Engel and right 3-Engel conjugators. Use the commutator
convention [x,a] = x^(-1)a^(-1)xa and a^x = x^(-1)ax.
If [x,a,a] = 1 for all x, then (a^x)^(-1)a commutes with a,
so a commutes with every conjugate of itself. Conjugating this
commutativity shows that all conjugates commute pairwise. The
normal closure of a thus has exponent dividing the order of a
when that order is finite.

If [a,x,x,x] = 1 for all x, Newell's theorem gives class at
most 3 for the normal closure of a. Its generators are
conjugates of a, so the preceding lower-central argument bounds
its exponent by the cube of the order of a. For a finite
positive cover with torsion conjugators of these two types,
multiply the resulting exponent bounds on their normal
closures, and then multiply by E for the quotient. This gives
a global exponent bound and works even without local finiteness
of the ambient group. [Engel survey, Newell's theorem](https://people.bath.ac.uk/gt223/paper57.pdf).

The same proof cannot replace right 3-Engel by left 3-Engel.
There are locally finite p-groups for every prime p with a
left 3-Engel element whose normal closure has unbounded
nilpotency class. These examples obstruct the bounded-class
step. The exponent of their normal closures is a separate
question for purposes of the positive-cover criterion.
[Locally finite p-group examples](https://arxiv.org/abs/2007.09882).

## The published left 3-Engel examples

In the odd-prime construction of Hadjievangelou, Noce and
Traustason, the displayed conjugator x has order p and its
normal closure M is metabelian by the defining relations.
Its normal closure has exponent dividing p². Two conjugates
of a left 3-Engel element generate a group of class at most
two, so their commutator has order dividing p by the
class-two commutator power identity. The derived subgroup of
M is abelian and generated by conjugates of these pair
commutators, so it has exponent dividing p. The abelianization
is generated by the images of the order-p conjugates and has
exponent dividing p as well. Thus this displayed element,
despite having a normal closure of unbounded class, does not
meet the unbounded-exponent requirement for a covering
conjugator. [Odd-prime construction](https://arxiv.org/pdf/2007.09882).
[Two-conjugate criterion](https://people.bath.ac.uk/gt223/paper57.pdf).

The full ambient group in that construction is residually
finite as well. In its defining presentation one can retain x
and a finite set of the a_i and send all other a_i to 1:
the normal-closure conditions and generator orders are
preserved, and each commutator relation either remains
unchanged or becomes trivial. The image is a finitely
generated subgroup of the locally finite group, hence finite.
Every element is fixed by one of these retractions.

For the original 2-group of Noce, Tracey and Traustason,
the subgroup generated using only finite indexing sets is
residually finite. In their Lie algebra a nonzero bracket
between indexed copies W_A and W_B propagates the union of
the indices, and the action of x preserves indices. For a
finite set F, the sum of the W_A with A not contained in F
is therefore an ideal, and the induced action is on a
finite-dimensional quotient over the field of order 2.
An element acting nontrivially is detected by such a finite
quotient if it moves x or some finite-index basis vector.
A word in generators with finite indices that moves an
infinite-index vector also moves a finite-index vector:
choose finitely many points in the input index, retaining
all of its intersections with the finitely many generator
indices and retaining one point outside their union.
The resulting output terms have precisely the same zero
tests and equality pattern of indices. The argument here
concerns the subgroup using finite generator indices.
[Original 2-group construction](https://arxiv.org/pdf/1811.12074).

### Uniform exponent for arbitrary subset indices in the 2-group

The original 2-group has exponent dividing 16, even allowing
arbitrary subset indices. This uses the Lie algebra multiplication
in the construction, rather than a finite-dimensional quotient.
Let R be the commutative algebra over the field of order 2
with basis e_A for subsets A of the index set, including
e_empty = 1. Multiply basis vectors by taking the union
when the sets are disjoint, and set their product to zero
otherwise. This is associative because the criterion for a
nonzero iterated product is pairwise disjointness. Its
augmentation ideal I is spanned by the nonempty indices.
Every element of I squares to zero: each basis term squares
to zero and all cross terms cancel in characteristic 2.

Use the original four-dimensional Lie algebra V on x,u,v,w
and extend scalars to R. The Lie algebra in the construction
embeds as the subalgebra consisting of the line on x and
the indexed copies of W, with z_A represented by z e_A.
Its adjoint generators are restrictions of 4-by-4 matrices
over R: 1 + ad(x) and 1 + e_A ad(z) for z in {u,v,w}.
These are invertible, since each corresponding adjoint
operator squares to zero. Modulo I all the indexed generators
become the identity and the remaining generator is an
involution. Hence the square of any product of these matrices
has form 1 + N with all entries of N in I.

In the characteristic polynomial of N, every coefficient
other than the leading 1 belongs to I, by reducing modulo I.
In particular those coefficients square to zero. Apply
Cayley–Hamilton over the commutative ring R and square the
result. All matrix terms in the polynomial commute, so
N^8 = 0. Thus (1 + N)^8 = 1. Every matrix product has
sixteenth power 1, and its restriction to the original
Lie algebra does too. This excludes the full original
2-group as an ordinary counterexample and bounds the
exponent of every conjugator's normal closure there.
[Original construction and Lie multiplication](https://arxiv.org/pdf/1811.12074).

### Sharper matrix bound and the later 2-group family

Let R be a commutative ring of characteristic p and I an
ideal whose elements are killed by the p^s-power map.
If an invertible d-by-d matrix g reduces modulo I to a
matrix with characteristic polynomial (t-1)^d, then
g has order dividing p^(s + ceil(log_p d)). The
characteristic coefficients of g^(p^s) are the p^s-th
powers of the corresponding coefficients of g. This is a
polynomial identity in the matrix entries: it holds for a
generic matrix over its fraction field by passing to the
eigenvalues in a splitting field, and therefore specializes
over every commutative ring of characteristic p. Thus the
characteristic polynomial of g^(p^s) is exactly (t-1)^d.
Cayley–Hamilton gives (g^(p^s)-1)^d = 0, and a final
power of p at least d gives the claimed identity.

In the original construction take p = 2, s = 1 and d = 4.
Reduction modulo I leaves only the identity and the
involution 1 + ad(x), both with characteristic polynomial
(t-1)^4. This sharpens the preceding bound from 16 to 8.

The same argument covers the family of Hadjievangelou and
Traustason. Their parameter n gives a Lie algebra on
x, v(0), ..., v(n-1), w, of dimension n+2, before adjoining
the subset indices. As in the original construction, the
index extension multiplies by disjoint unions, so its
adjoint generators are restrictions of matrices over the
same square-zero-element coefficient ideal. Reduction
modulo that ideal again leaves only the identity and the
involution 1 + ad(x). Each fixed-n group therefore has
exponent dividing 2^(1 + ceil(log_2(n+2))). All members
of this family are excluded individually as ordinary
counterexamples. The estimate varies with n and does not
assert a common exponent for the family.
[Later 2-group family](https://arxiv.org/pdf/2110.15685).

## Cyclic subgroups normalized by the coefficient group

For an ordinary cover of a locally finite p-group, let H
be the finite subgroup generated by its normalized
conjugators, and suppose H has exponent p^a. There is a
uniform order bound on cyclic subgroups normalized by H
when p is odd. If x has order p^n and H normalizes
the subgroup it generates, then every h acts there as
a unit u modulo p^n with u^(p^a) = 1. For odd p this
implies u is 1 modulo p^(max(0,n-a)). Indeed the unit
has p-power order so is 1 modulo p, and at each raising
to the p-th power the valuation of u-1 increases by one,
by the binomial theorem. Thus x^(p^a) is fixed by H.
Writing D = max_i v_p(d_i) + floor(log_p r), the fixed
element bound gives n ≤ a+D.

For p = 2 and n ≥ 2, write each unit as εv with ε in
{1,-1} and v congruent to 1 modulo 4. The sign ε is a
character χ of H and the same binomial valuation argument
for v shows that on y = x^(2^a) the action is exactly by
that sign. If the i-th normalized equation has conjugators
h_(i,1), ..., h_(i,d_i), set
s_i(χ) = sum_j χ(h_(i,j)). Its restriction to the subgroup
generated by y is the equation y^(k s_i(χ)) = b_i.

If a normalized equation has s_i(χ) = 0 and b_i = 1, it
holds everywhere on that subgroup. Terms with s_i(χ) = 0
and b_i ≠ 1 contribute nothing there. If there is no
zero signed degree with target 1, the repeated-power bound
gives n ≤ a + floor(log_2 r) + max_i v_2(|s_i(χ)|), with the
maximum over nonzero signed degrees. If none are nonzero,
there is no cover in this case. Since H has only finitely
many sign characters, unbounded orders of normalized
cyclic subgroups force a nontrivial sign character with a
zero signed degree and target 1. For such a character
the corresponding equation is balanced between its two
signs. This reduction applies to cyclic subgroups actually
normalized by H and does not bound products of arbitrary
conjugates whose cyclic subgroups are not H-invariant.

## A uniform polynomial for solvable orbit subgroups

The finite-action hypothesis in the orbit argument can be removed.
Start with a finite relative cover P_i(x) = b_i for 1 ≤ i ≤ r.
Each P_i is a nonempty product of images under automorphisms
from the group A generated by the cover automorphisms. Put D = r!
and set Q_i(x) = P_i(x^D). For any A-invariant subgroup U,
restrict the original cover to U and project to U/[U,U].
Each projected P_i is a homomorphism on this abelian group.
Its nonempty fibers are cosets of its kernel. The finite
coset-cover bound gives an index at most r for at least one
kernel. Its corresponding projected Q_i is therefore trivial.

Take the composition Q of the Q_i in a fixed order, using every
i once. Each Q_i preserves U and [U,U]. For any fixed U, as soon
as the particular Q_i that is trivial on its abelianization is
applied, the composition enters [U,U], where the remaining maps
preserve it. Thus the same Q sends U into [U,U] for every
A-invariant U. In an abelian p-subgroup one can replace D by
p^floor(log_p r), since the index of the selected kernel is a
power of p. There is no rank restriction.

For each x, take U to be the subgroup generated by its A-orbit.
The iterates of Q preserve U and successively move down its
derived series. Whenever the orbit subgroups have derived
length at most a fixed l, the l-fold iterate of Q is a
global positive identity, without any restriction on the
size of A. The degree of Q is the product of the r
degrees D d_i. When the orbit subgroups are solvable but their
derived lengths are unbounded, this argument yields a
possibly different termination depth for each input.

## Derived-depth bounds and the stable orbit image

Let Q be the uniform orbit polynomial constructed above and let
U be the subgroup generated by an input's orbit. For every
nonnegative integer k, Q^k(U) lies in the lower central term
γ_(2^k)(U). Indeed Q carries each A-invariant lower central
term into its own derived subgroup, and
[γ_j(U), γ_j(U)] is contained in γ_(2j)(U).
Thus on every orbit subgroup of nilpotency class at most c,
at most ceil(log_2(c+1)) iterations suffice. The same Q and
the same depth bound work even when the sizes or exponents
of these orbit subgroups are unbounded.

For unbounded depths, there is a stronger stable-image
reduction than taking the intersection of the finite
images. Define U_0 = U and U_(β+1) = [U_β,U_β], with
intersections at limit stages. Every term is A-invariant
and Q carries it into the next. Let S be the stable term,
so S is perfect. The quotient U/S has a transfinite
derived series terminating at 1: the projected series is
continuous, since S lies in every term through the
stabilization stage. The relative lifting theorem for the
transfinite residual series applies, since abelian groups
lie in its factor class. It gives a single positive
polynomial on U with values in S. Therefore the restriction
of a counterexample's cover to any invariant subgroup U
can only fail to yield a relative identity on U if the
restricted cover on S also fails to yield one. In particular,
if U has trivial transfinite derived residual, the
restricted cover gives a relative identity on U, regardless
of the length of its derived series.

This last polynomial can depend on U. For locally finite
p-groups and finite coefficient action, each orbit subgroup
is finite, so its stable term is already trivial. The
global question in that case is whether one can choose a
single polynomial on all such orbit subgroups without a
bound on their derived lengths. The transfinite reduction
for one subgroup does not give that uniform choice.

## Contraction of an individual word on abelian sections

For a finite p-group H of conjugators, a single normalized
word P of degree divisible by p contracts every H-invariant
abelian section of bounded p-exponent, even without the
other equations in the cover. On an abelian section of
exponent dividing p^e the word acts as the element
u = Σ_j h_j of (Z/p^e Z)[H]. Its reduction lies in the
augmentation ideal J of F_p[H], since its degree is zero
modulo p. One has J^|H| = 0. For a proof, every simple
F_p[H]-module is trivial: a central element of order p
acts with nonzero fixed space because its difference from
the identity is nilpotent. Its fixed space is a submodule,
and induction on the quotient proves the claim. A
composition series of the regular module consequently
has |H| trivial factors, each killed by J.

It follows that u^|H| is divisible by p in the integral
group ring and u^(e|H|) acts as zero on the abelian section.
In particular, if the abelian sections of an invariant
solvable orbit subgroup's derived series have exponents
dividing p^(e_0), ..., p^(e_(l-1)), then the single P
kills that orbit subgroup after at most
|H| Σ_j e_j iterations. At each step with abelian quotient
the word preserves the kernel, so one may sum the depths
needed for the successive quotients. The same proof applies
to any finite H-invariant normal series in the orbit group
with abelian sections of the indicated exponents.

This is a bound on iterates of each divisible-degree word
separately. It cannot provide uniformity when the sum of
the section exponent bounds grows along the family of
orbit subgroups. The cover-derived polynomial Q from the
earlier argument avoids dependence on the section exponents
but still requires uniform control on the derived depth.

## Dihedral obstruction to a uniform centralizer or class bound

Put G_n = <r,s> with r of order 2^n, s of order 2, and
srs = r^(-1), for n ≥ 2. The two fixed quadratic equations
x² = 1 and (xs)² = 1 give an essential cover in every G_n.
All reflections satisfy the first and all rotations satisfy
the second. The rotation r and reflection rs witness that
neither single equation covers. The normalized conjugators
generate the fixed order-two group <s>.

The centralizer of s consists of two rotations and two
reflections, so its index is 2^(n-1). Moreover, take the
input rs. Its conjugate by s is r^(-1)s, and the product
of those two reflections is r². The orbit subgroup is
dihedral with rotation subgroup <r²> and nilpotency class
n-1. The normal closure of s in G_n is likewise
<r²,s>, since conjugation by r gives r^(-2)s and the
quotient by <r²,s> has order two. Thus the fixed cover
does not bound the coefficient centralizer index, the
exponents or nilpotency classes of orbit subgroups, or
the exponent or nilpotency class of the coefficient's
normal closure. In particular these bounds cannot be
extracted just from the number and degrees of essential
covering equations and the abstract marked coefficient group.

Nevertheless every member satisfies the same positive
identity (x²s)² = 1, since x² always belongs to the
rotation subgroup. All orbit subgroups have derived
length at most two, consistent with the earlier uniform
orbit result. This family leaves open whether the cover
bounds derived length or yields a uniform polynomial by
some other means.

## Derived length under constant-free laws and odd-prime quadratics

A finite p-group satisfying a fixed nontrivial constant-free
positive law has a normal nilpotent subgroup of class bounded
in terms of the law, with quotient of bounded exponent, by
Burns, Macedońska and Medvedev. If the orbit subgroup is
generated by at most m elements, its image in this quotient
has bounded order by the restricted Burnside theorem.
Intersecting with the nilpotent subgroup gives an extension
of bounded derived length by a group of bounded order.
Consequently any family of finite p-groups with a common
constant-free positive law, a common bound on the number of
coefficient conjugators in an orbit, and a fixed marked
cover admits the uniform positive polynomial from the orbit
argument. In particular a candidate family with orbit derived
lengths tending to infinity cannot share a nontrivial
constant-free positive law. This inference requires a law on
whole groups, rather than a law on the generating orbit or
a cover by equations with constants.
[Positive-law theorem](https://www.sciencedirect.com/science/article/pii/S0021869397970885).
[Restricted Burnside theorem](https://www.cambridge.org/core/journals/journal-of-the-australian-mathematical-society/article/bounds-in-the-restricted-burnside-problem/14AAE25963E0491E5C937008442EB3B2).

Independently, the remaining quadratic case has a uniform
solution at every odd prime. In a locally finite p-group,
let r quadratic equations cover the group and put D = r!.
The earlier quadratic reduction gives for every x a
coefficient conjugator b_i that inverts x^D. The induced
action of b_i on the cyclic subgroup generated by x^D has
order dividing the order of b_i, a power of p. Inversion
has order two unless x^D has order at most two. If p is
odd this forces x^D = 1. Thus an r-equation quadratic
cover forces exponent dividing the p-part of r!, regardless
of the conjugators or the size of the locally finite group.
The dihedral family shows that the same exponent conclusion
fails at p = 2.

## Joining two inverters with a finite-order product

Suppose two automorphisms α and β have product of finite
order m on an invariant subgroup containing the D-th powers,
and each D-th power z is inverted by α or β. Take the positive
word consisting, in order, of the images of z under
the automorphisms
1, α, αβ, αβα, ..., (αβ)^(m-1), (αβ)^(m-1)α.
Composition of automorphisms is read from right to left.

If α inverts z, every even-positioned automorphism in this
zero-based list is followed by its right translate by α.
Their values on z are inverse pairs, so the product is 1.
If β inverts z, every odd-positioned automorphism is followed
by its right translate by β, counting cyclically. The last
one is followed by 1 because (αβ)^m fixes z. The interior
pairs cancel, leaving the two endpoints, which also cancel.
This argument uses no commutativity between α and β.

For two ordinary quadratic covering equations, take D = 2
from the repeated-power reduction and use the two inverting
conjugations it supplies. When their product has finite order
as an automorphism on the power subgroup, the displayed word
with z = x² is a global positive identity of degree 4m.
This applies in particular to two quadratic equations in
any locally finite group, including locally finite 2-groups.
The construction handles the two options via two alternating
pairings; it does not supply simultaneous cancellation for
three or more inverting conjugators.

## Joining a third inverter and reducing the marked action

The alternating-pair word W for α and β from the preceding
section kills both inversion cases in either reading direction:
reversing the list preserves both noncrossing pairings of
inverse values. Thus its concatenation with its reversal is a
palindromic positive polynomial P that kills both cases.

Suppose a third inverter γ conjugates the unordered pair
{α,β} to itself in the action on the power subgroup. Let
P' be obtained from P by conjugating every automorphism
label by γ. This remains a palindrome and also kills the
two original inversion cases, because it is an alternating
pair construction for the same pair in its possibly swapped
order. Conjugation by γ exchanges P and P', since γ²
centralizes both labels. When γ inverts z, it sends P(z) to
P'(z)^(-1) and P'(z) to P(z)^(-1), by the palindrome
property. Hence T(z) = P(z)P'(z) is inverted by γ and
vanishes on the other two cases. The positive polynomial
T(z)γ(T(z)) kills all three. No commutation of α and β is
required; γ may exchange them. The case where γ centralizes
them needs only the palindrome P followed by the shorter norm.

A separate reduction applies when the marked action H is
finite and has a normal subgroup C whose orbit elements
commute pairwise for each input z under consideration.
In a fixed order form N_C(z) = ∏_(c in C) c(z). It is
fixed by C, because C permutes the factors of this commuting
product. If h in H inverts z, then h inverts N_C(z):
conjugation by h permutes C and h(z) = z^(-1), so the
factors become inverses of the same commuting family.
Consequently the remaining inversion cases act through
H/C on the C-fixed subgroup. If the original inverter
list maps to at most two elements of H/C, apply the
one-inverter norm or the alternating-pair construction
on that subgroup after N_C. If the image generates an
abelian action, use the palindromic composition. These
are uniform positive substitutions even when the
original marked action is nonabelian and contains more
than two inverting conjugators.

## Inverters generating normal cyclic subgroups

Let H be the marked group of automorphisms, and suppose an
inverter γ generates a cyclic subgroup normal in H. If γ
inverts z, then so does every H-conjugate of γ. In fact a
conjugate is a generator power of γ; for even order that
power is odd, and for odd order inversion by γ implies
z = z^(-1). It follows that γ inverts every individual
orbit value h(z), since h^(-1)γh inverts z.

Suppose a positive word W in orbit values already kills
the inversion cases for a list of other automorphisms.
Its reverse also kills those cases: replace z by z^(-1),
which is inverted by the same automorphisms, and invert
the resulting word. Thus P = W followed by its reverse
is a palindrome killing the same list. When γ inverts z,
it inverts every factor of P, so γ(P(z)) = P(z)^(-1).
The word P(z)γ(P(z)) kills the enlarged list. Repeating
this construction allows any number of inverters generating
normal cyclic subgroups to be appended to a solved list.
In particular, at most two other inverters suffice when
their product has finite order.

This settles all triples in the dihedral action of order
eight. Every rotation generates a normal cyclic subgroup.
A triple containing a rotation can therefore start with
the other two automorphisms and append the rotation. For
three distinct reflections, write them r^i s, with r of
order four. Two of their indices have the same parity,
hence differ by two, and the third has opposite parity.
Conjugation by the third interchanges the first two:
it sends r^i s to r^(2j-i)s when the third index is j.
The preceding pair-normalizing construction applies.
Repeated inverters need only be listed once. This leaves
the full four-reflection list and triples in larger
nonabelian actions as separate cases.

## Joining a pair of inverters differing by a central involution

Let P be a positive word in orbit values that already kills all
inversion cases in a list L. Suppose q normalizes L under
conjugation and c is a central involution of the marked action.
Write P_q for the word obtained by right multiplying each
automorphism label of P by q. Thus P_q(z) = P(q(z)).
This also kills L, because if h in L inverts z then
q h q^(-1) in L inverts q(z). The reversed word also kills L.

Form W from P followed by the reverse of P_q. If q
inverts z, then the second block evaluates to P(z)^(-1).
If cq inverts z, then q(z) = c(z)^(-1). Centrality of c
shows that the second block evaluates to c(P(z))^(-1).
In this case W(z) = P(z)c(P(z))^(-1), which is inverted
by c. Hence W(z)c(W(z)) kills the original list and both
new inverters q and cq. The construction multiplies the
degree of P by four.

For the dihedral action of order eight, start with the
two even-index reflections s and r²s and the alternating
word P with labels 1, s, r², r²s. Take q = rs and c = r².
Conjugation by q exchanges the two even-index reflections,
and the two new cases are rs and r³s. This gives an explicit
16-factor positive word for all four reflections. The exact
free reductions were also checked by replacing every label
r^j s by the inverse of r^(j-k) for each k = 0,1,2,3 in
turn. By the normal-cyclic construction, rotations can
then be appended, so every marked list in this dihedral
action admits a simultaneous positive cancellation word.

## Joining every inverter in finite generalized dihedral 2-actions

Let A be any finite abelian 2-group and consider the marked
action of A ⋊ <s>, where s has order two and acts on A by
inversion. There is one positive word that kills every input
inverted by a reflection a s. This holds even when distinct
marked automorphisms act identically on the underlying group.
We construct a word with degree 2^|A| by induction.

For trivial A take the two labels 1,s. Otherwise choose a
subgroup B of index two in A and a representative a of the
other coset. By induction take a word P in labels from
B ⋊ <s> that kills every B-reflection. Use the same smaller
word as a list of blocks. For a rotation label b in that list,
insert the block P(b(z)), explicitly right multiplying each
label of P by b. For a reflection label b s in the smaller
list, insert the reverse of the block P(b a s(z)). Both
substitutions are positive products of labelled orbit values.

If z is inverted by a reflection in B s, each block is
trivial. Indeed b and b a s both normalize the set B s by
conjugation: elements of A translate reflection indices by
doubles, and conjugation by s negates the index. The reverse
of a block is also trivial, by working on z^(-1), which
has the same inverter.

If z is inverted by h = b_0 a s, where b_0 belongs to B,
put Y_b = P(b(z)). The rotation blocks are Y_b. Since
a s = (-b_0) h in additive notation for A, the block for
label b s evaluates to Y_(b-b_0)^(-1). These substitutions
satisfy exactly the inverse-pair relations for the
b_0 s reflection of the smaller generalized dihedral
action. The inductive word cancels with these relations,
so the entire substituted word is trivial. The length
squares at each index-two step, giving the stated degree.

Every rotation generates a normal cyclic subgroup in the
marked generalized dihedral action. Append the rotations
by the normal-cyclic inverter construction. Thus any
quadratic cover whose inverters generate a finite generalized
dihedral 2-action yields a global positive identity. The
recursion was also checked by exact free reductions for
cyclic A of orders 1, 2, 4, 8, and 16.

## Joining inverters in every finite metabelian 2-action

The generalized-dihedral word for an abelian 2-group K
has an abstract shift property. For each t in K, interpreting
its rotation labels b as Y_b and its reflection labels b s
as Y_(b t)^(-1) makes it cancel, for arbitrary values Y_b
in any group. This is just the inverse-pair interpretation
of the reflection t^(-1)s.

Now let H be a finite metabelian 2-group of marked
automorphisms, with K an abelian normal subgroup and H/K
abelian. Start with a positive word P that kills all
inversion cases in K by the commuting case. Suppose P
kills every inverter in a union L of K-cosets. To adjoin a
new coset Kq, use a generalized-dihedral word for K as a
list of blocks. Its rotation label b is interpreted as
P(b(z)), and its reflection label b s as the reverse of
P(bq(z)), using composition for these automorphism labels.

For an inverter in L, every block is trivial, because
conjugation by every element of H preserves each coset
of K, and reversal preserves the cancellation. If instead
h = u q inverts z, then q(z) = u^(-1)(z^(-1)).
Writing Y_b = P(b(z)), the reverse block is precisely
Y_(b u^(-1))^(-1). The shift property gives simultaneous
cancellation for all u in K. Repeat for the finitely many
cosets of K. No splitting or special action on K is needed,
and choosing K = [H,H] gives the assertion for all finite
metabelian 2-groups. The nonsplit quaternion action of
order eight was checked by exact free reductions.

Thus a quadratic cover whose inverter action is a finite
metabelian 2-group gives a global positive identity. The
argument uses abelianness of K only for the shift word
and the starting word on K. It does not yet produce the
shift word for a nonabelian normal subgroup.

## Shift cancellation and the wreath-product test

For a finite group K, formulate the shift condition using
positive letters P_b and M_b for b in K. The condition is a
nonempty word that reduces to 1 after every substitution
P_b ↦ X_b, M_b ↦ X_(bt)^(-1), where t ranges over K and
the X_b freely generate a group. This condition is inherited
by subgroups L of K. Choose representatives of the left
cosets of L and replace each index b by its L-component
in that choice of representatives. For t in L this
replacement commutes with right multiplication by t, so
the relabelled positive word still reduces to 1.

There is also a converse reduction from the universal
inverter problem. Form H = (K × K) ⋊ <s>, with s swapping
the two coordinates. For a shift t in K let h_t = (t,t^(-1))s,
an involution. Take a putative positive cancellation word
in H-labelled orbit values for the list of all h_t.
Relabel each (a,b) by P_a and each (a,b)s by M_a.
Under the shift choice u, right multiplication by
h_(u^(-1)) sends (a,b) to (au^(-1),bu)s, and sends
(a,b)s to (au,bu^(-1)). Thus the shift substitution
sends the values of any two H-labels differing by that
right multiplication to inverse elements. In the free
inversion model, the orbit-label variables are free
except for those inverse-pair relations. So the
relabelled word must cancel in every shift model.

Conversely, if every finite 2-group has the shift
condition, every finite 2-group H has a universal
inverter word. Induct on its order and choose a normal
subgroup K of index two. Start with the inductive word
for all K inverters. Apply the block construction for
the other coset, now using the shift word for this K.
That construction needs only that conjugation preserve K,
and no longer needs K abelian once the shift word is
available. Together the two reductions show that solving
the universal-word problem for all finite 2-actions is
equivalent to solving simultaneous shift cancellation
for all finite 2-groups. This equivalence concerns the
formal inverse-pair model, and does not turn a failure of
that model into a counterexample to MO 428515.

## Shortest possible shift words

Let a_b and m_b count the occurrences of P_b and M_b
in a simultaneous shift word for K. Abelianizing the free
reduction for shift t gives a_b = m_(b t^(-1)) for every
b,t. Hence all 2|K| counts are equal, and the length must
be a positive multiple of 2|K|.

Cyclic K attains the minimum. In additive notation modulo
n, arrange the labels around a circle as
P_0, M_0, P_1, M_(-1), ..., P_(n-1), M_(-(n-1)).
For shift k the matching sends position 2i to position
2(k-i)+1, indexing positions modulo 2n. It is the
reflection matching of the regular 2n-gon. Its chords are
parallel and noncrossing, so by deleting the innermost
pairs the resulting free word reduces to 1. This gives
a 2n-factor word for all reflections in a cyclic
dihedral action, improving the earlier recursive bound.
Exact free reductions verified it for n from 1 through 64.

At length 2|K| each label must appear exactly once.
For each shift the inverse matching is unique, so free
reduction is equivalent to that matching being noncrossing.
The endpoints of any chord in a noncrossing perfect
matching have opposite position parity, since either
intervening arc must itself be perfectly matched. Every
P-label is paired with every M-label by some shift.
Consequently all signs must alternate around the circle.

This gives a finite exact test at the minimum length.
Rotate the circle to start with a positive label, then
normalize its index to 1 by common left translation.
Normalize the first negative index to 1 by translating
only the negative indices on the right, which merely
reparametrizes the shifts. For each of the 7! remaining
positive orders in a group of order eight, extend the
negative order one index at a time. With each extension
check the new chord against all previously assigned
chords for every shift. A branch is rejected exactly when
two chords interleave. The search examined all 5,040
positive orders for both the dihedral and quaternion
groups of order eight, and found no completion for
either. Therefore their shift words, if they exist,
have length at least 32. Failure at the minimum length
does not exclude repeated labels at larger lengths.

## Shift cancellation modulo every finite nilpotent depth

For every finite group K and every c there is a nonempty
positive shift word that works in every group nilpotent of
class at most c. This statement does not require K abelian.
Let F be the free group on X_b for b in K, and let φ_t
be the shift evaluation. Inductively construct W with
φ_t(W) in γ_d(F) for every t, starting at d = 1 with any
single positive label. Work additively in
L_d = γ_d(F)/γ_(d+1)(F). Products of the evaluated words
there add their classes. The automorphism that inverts
each free generator acts on L_d by (-1)^d, by
multilinearity of weight-d commutators.

If d is even, concatenate W with the reverse of W.
Reversal of an evaluated word is the inverse of its
image under generator inversion. Its class in L_d is
therefore the negative of the class of W, for each t.
This raises the depth by one.

If d is odd, first concatenate all words obtained from W
by right multiplying only the negative labels by u, one
block for each u in K. Evaluating at t then sums the
classes of φ_(ut)(W), so the resulting class is independent
of t. Next concatenate all common right translations of
this new word, one block for each v in K. Evaluating a
common translation by v is the same as evaluating at
v t v^(-1) and then permuting the free generators by
X_b ↦ X_(bv). The resulting word V consequently has the
same class for all t, and that class is invariant under
all right translations of the free-generator indices.

Exchange P_b and M_b in a copy of V. Evaluating the
exchanged word at t is the same as evaluating V at
t^(-1) and sending X_b to X_(bt)^(-1). The common
class was right-translation invariant, and generator
inversion negates it in odd degree d. Thus V followed
by its exchanged copy has class zero for every shift
and raises the depth by one. Every operation constructs
a nonempty positive word. Iteration through d = c proves
the bounded-class claim.

This supplies a word for every fixed nilpotent depth,
including for the two nonabelian groups of order eight.
It does not produce a single word that lies in every
lower central term at once. The repeated-label free
cancellation question is therefore stronger than finding
such a word in each nilpotent quotient separately.

## All quadratic covers in locally finite groups

A finite quadratic cover of any locally finite group G yields
a global positive identity. This uses the distribution of
the original square fibers on finite subgroups, and does
not require a free cancellation word for arbitrary marked
actions.

Write the r covering equations as (x a_i)^2 = b_i by moving
constant terms, and include all a_i and b_i in a finite
coefficient subgroup. For each x in G take the finite
subgroup F generated by x and those coefficients. Some
equation covers at least |F|/r elements of F. Right
translation by a_i means that its corresponding square
fiber has that same size. Choose g in the fiber. For y
in F,
(y g)^2 = g^2 if and only if g y g^(-1) = y^(-1).
Thus an inner automorphism of F inverts at least |F|/r
elements. Theorem 1.1.3(1) of Bors bounds both the index
of the solvable radical Rad(F) and its derived length
in terms of 1/r. Let I and l be integer bounds for these
two quantities, independent of x and F.
[Bors, finite groups with many inverted elements](https://arxiv.org/pdf/1601.04311).

The precomposition x ↦ x^(I!) takes the chosen x into
Rad(F), since the order of its image in F/Rad(F) divides
the index. This radical is invariant under every
coefficient conjugation from F. Apply the single orbit
polynomial Q constructed from the original cover by
composing all normalized left sides after the r!-power
substitution. Since Q maps every invariant subgroup into
its derived subgroup, the l-fold iterate of Q kills
Rad(F), uniformly in F. The composite with x ↦ x^(I!)
is therefore one global positive identity on G. For
locally finite solvable groups one may take I = 1.
For general locally finite groups the bound uses Bors'
index assertion as well as the derived-length assertion.

The same proof only needs a uniform positive lower bound
on the proportion covered by quadratic equations in every
finite subgroup containing the fixed coefficients. The
remaining covering equations may then have arbitrary
positive degrees. Use the quadratic subfamily to obtain
the uniform finite-group bounds and the full cover to
construct Q. The general problem still allows covers
with no such quadratic density.

## Localizing the degree-three case

An ordinary cover of a locally finite 2-group by equations
of degrees at most three gives a global positive identity.
In an infinite such group, the linear and cubic equations
have singleton fibers by the coprime-degree lemma. Remove
those singletons by the one-translate construction. The
remaining quadratic cover gives an identity by the
finite inversion argument above. Finite groups already
have bounded exponent. In a locally finite p-group for
p > 3, all those equations are coprime-degree, so a group
with an r-equation cover has at most r elements. For p = 3,
the singleton removal reduces the infinite case to a
cover by cubics alone.

Consequently, for a torsion locally nilpotent group with
an ordinary cover of degrees at most three, only the
3-primary factor can obstruct a global identity. The
primary factors inherit ordinary covers by projection.
Apply the direct-product Hall argument to the restricted
product, using the identity on the complement of the
finite head and the individual identities on the head.
In this argument a bounded collection of small factors
cannot create a new obstruction. This reduction concerns
ordinary covers on the torsion group and does not assume
that arbitrary outside automorphisms of a torsion
subgroup are inner on its primary factors.

For an arbitrary cubic equation normalize it to
P(x) = x α(x) β(x) = b. If g is one solution, write x = yg.
Then P(yg)P(g)^(-1) =
y (inn(g) α)(y) (inn(g α(g)) β)(y).
Thus a cubic fiber is a translate of the set on which
the product of three specified automorphic images is 1.
For a true cube fiber the two automorphisms in this
expression are successive powers of inn(g), but for
independently chosen intervening coefficients they need
not be powers of one automorphism. The finite theorem
about an automorphism agreeing with cubing gives a
solvable-radical index bound under a different hypothesis
and does not give the needed derived-length bound.
[Bors, finite groups with many inverted, squared or cubed elements](https://arxiv.org/pdf/1601.04311).
The unresolved finite-group step here is to control the
derived length from a large fiber of the twisted cubic
product, in particular on finite 3-groups.

## Removing targets from shifted power covers

In a locally finite group G, a finite ordinary positive
cover can discard any subfamily whose solution sets each
lie in a right coset of an infinite-index subgroup, at
the cost of finitely many left translates of the remaining
equations. Suppose there are k discarded cosets. Take a
finite subgroup F such that [F : F ∩ H] > k for every
subgroup H in those cosets. To construct F, take k+1
representatives of distinct right cosets for each H and
generate a subgroup from all chosen representatives.
Local finiteness makes F finite. For any x in G, the
elements f of F with f x in one discarded coset form
either an empty set or a right coset of F ∩ H in F.
The union of the k possibilities has size less than |F|.
Thus some f x is covered by a remaining equation, and
substituting f x in all the remaining equations for
all f in F gives the new cover.

Apply this to a cover by shifted power equations
(x a_i)^(d_i) = b_i. The solution set lies in
C_G(b_i) a_i^(-1), since every element commutes with
its powers. Discard the equations whose b_i have
infinite conjugacy classes. The surviving targets have
finite conjugacy classes, and this remains true after
translating the equations: substituting f x gives the
equivalent equation (x a_i f)^(d_i) = f^(-1)b_i f.
In a locally finite group the normal closure of a
finite collection of finite conjugacy classes is
finite, since it is generated by their finite union.
Quotient by that finite normal subgroup. The resulting
cover consists of equations (x a_i)^(d_i) = 1, with
degrees inherited from the original cover. Any global
positive identity on the quotient lifts to a polynomial
taking values in the finite kernel, and a final
exponent power gives an identity on G.

In particular the shifted-cube case reduces to a group
covered by finitely many right translates of the
elements satisfying x³ = 1. This is a finite-translate
cover, which differs from the hypothesis that these
elements contain a translate of every finite subset
used in the theorem of Makarenko and Khukhro. For
independently twisted cubic words the outputs need
not commute with a single translated variable, so
the same centralizer pruning has not been justified.
[Makarenko–Khukhro, largely splitting automorphisms](https://www.mathnet.ru/eng/al31).

## Cube-one translates need not contain a large subgroup

A cover by two translates of the cube-one set need not
give any finite-index subgroup of exponent dividing three.
Let N be the direct product of two Prüfer 3-groups, written
additively, and take G = N ⋊ <s> with s of order three
acting by the integral matrix
M = [[0,-1],[1,-1]]. This matrix satisfies
1 + M + M² = 0 and M³ = 1. The group is locally finite:
any finitely many elements lie in the semidirect product
of <s> with the subgroup of N killed by 3^n for some n.

Both nonidentity cosets of N consist of cube-one elements;
the semidirect product cube in either such coset is
given by the zero norm 1 + M + M². It follows that
x³ = 1 and (xs)³ = 1 form a cover, and both are necessary
because N has elements of order greater than three.
The polynomial (x³s)³ = 1 is global since x³ belongs to N.
Every finite-index subgroup of G contains N. Indeed its
normal core gives a finite quotient of G, and the image
of the divisible abelian group N in any finite group
is trivial. Thus its cube-one set contains a coset of a
finite-index subgroup but contains no finite-index
subgroup. Its proportion of cube-one elements over the
natural finite subgroups tends to 2/3, so a uniform
fraction of roots below this value cannot alone bound
exponent, even when two translates cover.

A finite-index coset contained in the cube-one set would
still suffice for the original task. If the subgroup
has index d, replace x by x^(d!) to enter it, then
multiply on the left by the coset representative and
cube. The example shows that the distinction between
a coset and the subgroup itself is necessary here.
For comparison, Laffey's bound says that a finite 3-group
with more than 7/9 of its elements cube-one has exponent
dividing three, a density much stronger than the lower
bound supplied by a two-translate cover.
[Largeness and equational probability, Laffey's bound](https://ambp.centre-mersenne.org/item/10.5802/ambp.388.pdf).

## Finite irreducible components force a covering coset

Give a group G the topology with the solution sets of
one-variable positive equations as a closed subbasis.
Left and right translations, conjugations and inversion
are homeomorphisms. Inversion preserves the subbasis
because substituting x^(-1) and inverting the equation
reverses the word and restores positive variable
occurrences. This argument only needs separate continuity
of multiplication.

Suppose this topology has finitely many irreducible
components. The product XY of two irreducible subsets is
irreducible. If XY is contained in the union of two
closed sets, each translate xY lies in one of the two.
For each of those closed sets, the condition on x that
xY lie in it is closed, by intersecting the conditions
over y in Y. Irreducibility of X forces the whole XY
into one closed set.

In particular, two irreducible components containing 1
must coincide, because their product is irreducible
and contains both. The unique component U through 1 is
a subgroup: its inverse is the same component, and
its product with itself is irreducible and so lies in U.
Conjugation fixes U, and translating any component by
the inverse of one of its points makes it a component
through 1. Thus the components are exactly the cosets
of the finite-index normal subgroup U. In a finite
positive cover, each component must lie entirely in
one covering equation by irreducibility. The equation
containing U gives a global positive identity on G
after substitution of x^[G:U]. For shifted cube covers
this proves the existence of a cube-one coset of U
by translating the component within its covering set.

This applies when the positive-equation topology is
Noetherian, or when the ordinary one-variable group
Zariski topology is Noetherian, since the positive
topology is coarser. In particular it applies to
equationally Noetherian groups. Finiteness of the
components suffices even without the full descending
chain condition. The proof does not establish that
an arbitrary locally finite group with a cube-one
translate cover has this finiteness property.
[Equational Noetherianity and group Zariski topology](https://web.stevens.edu/algebraic/alexeim/Publications/All_files_temp/algeom3_final_89.pdf).

## Cube-one cosets in stable groups with a finite-index connected component

Let G be a stable group with a definable connected
component U of finite index, as holds in particular for
groups of finite Morley rank. Suppose T = {x : x³ = 1}
has finitely many right translates covering G.
A definable subset is generic in a stable group if
finitely many right translates cover, and a connected
stable group has a unique generic type. In particular
finite intersections of translates of a generic
definable subset of U are nonempty.
[Stable generic types and connected components](https://people.dm.unipi.it/berardu/Didattica/2009-10TM/Pillay-stable-groups.pdf).

Restrict the finite translate cover to U. The generic
type of U belongs to one of the translated sets, so
T has a generic intersection with some coset aU,
after identifying that coset with U by translation.
Choose g of order dividing three in that intersection.
Changing the representative from a to g preserves
genericity. The automorphism induced by conjugation
by g on U has order dividing three, and
(yg)³ = 1 is its splitting equation
y α(y) α²(y) = 1. Its solution set is generic in U
and hence thick there. The largely splitting theorem
of Makarenko and Khukhro makes the splitting equation
hold on all of U. Thus Ug is wholly cube-one.
Substitution of x^[G:U] into that coset gives a
global positive identity. This uses stability of the
group and the finite-index connected component,
not local finiteness.
[Makarenko–Khukhro, Theorem 1](https://www.mathnet.ru/eng/al31).

For arbitrary groups one still gets a complementary
constraint from the same theorem with the identity
automorphism. Unless G has exponent dividing three,
T is not thick. Finitely many translates of its
complement cover G, by taking
complements of a finite collection of translates of
T with empty intersection. Thus both T and its
complement are syndetic in any non-exponent-three
shifted cube example. A general route from these
two properties to a cube-one coset is still lacking.

## The stable-group cube-one result without a definable component

The previous conclusion holds for every stable group G;
its connected component need not itself be definable
or of finite index. Work in a sufficiently saturated
elementary extension M of G. In stable group theory
H = M^0 is the intersection of the definable finite-index
subgroups, is a normal type-definable subgroup, and
is the left stabilizer of each generic type. The
generic types are supported on the cosets of H.
[Pillay, Stable groups II](https://academicweb.nd.edu/~apillay/pdf/preprints/godel-lecture.pdf#page=11).

The finite cover transfers to M. The cube-one set T is
definable, invariant under conjugation, and syndetic,
so take a generic type containing T, supported on a
coset of H. By saturation choose g in the intersection
of that coset with T. For any finite family of elements
h_i in H, the same type contains each h_i T and the
coset Hg, by left invariance under H. Saturation
therefore gives a point in their intersection within
Hg. Right translating by g^(-1) shows that the
splitting equation for inn(g) has a thick solution
set in H. As g³ = 1, the largely splitting theorem
applies on the abstract group H and gives Hg contained
in T. This step does not use definability of H.
[Makarenko–Khukhro, Theorem 1](https://www.mathnet.ru/eng/al31).

Since H is the intersection of the definable finite-index
subgroups and T is definable, compactness now finds
finitely many such subgroups whose intersection V
already satisfies Vg ⊆ T. If e = [M:V]!, then
(x^e g)³ = 1 for every x in M. The assertion that
there exists a parameter g for this identity is a
first-order sentence for that fixed e. It transfers back
to G by elementarity. Equivalently, one can transfer
the defining formula of V and the finite-index bound
along with the coset condition to obtain a cube-one
coset in G itself.

Thus a shifted cubic cover with cube-one targets in
any stable group yields the requested global positive
identity. This argument uses the order-three splitting
theorem and gives no corresponding saturation step for
arbitrary independently twisted cubics.

## Local stability of the cube-one set suffices

Let T be the cube-one set of an arbitrary group G. Assume
only that the relation δ(x,y) given by yx in T is stable:
for some k there are no sequences a_1,...,a_k and
b_1,...,b_k for which δ(a_i,b_j) holds exactly when
i ≤ j. Suppose finitely many translates of T cover G.
The local stable group theorem of Conant, Pillay and Terry
applies to the Boolean algebra of finite combinations of
left translates of T. It supplies a finite-index subgroup
U defined in that algebra, with a unique generic type
on each of its left cosets. A generic set belongs to
some generic type, where generic means syndetic.
[Local stable group theorem, Fact 2.1 and Theorem 2.3](https://arxiv.org/pdf/1710.06309).

The subgroup U is normal in this application. Indeed
T is conjugacy-invariant, so conjugation preserves the
Boolean algebra of its translates. The minimality of U
among finite-index subgroups in that algebra implies
that every conjugate of U equals U. Since T belongs
to a generic type on some coset, choose a representative
g in T on that coset. The unique generic type there
is invariant under left translation by U, since those
translations preserve the coset. For any finite family
h_i in U, the same type therefore contains all the
h_i T and the coset. Right translating by g^(-1), the
set of y in U with (yg)³ = 1 is thick in U. The largely
splitting theorem applies to inn(g), whose order
divides three, and gives Ug ⊆ T.
[Makarenko–Khukhro, Theorem 1](https://www.mathnet.ru/eng/al31).

Hence global stability can be replaced by a single
forbidden half-graph bound on the cube-one translate
family. Compactness also gives a uniform bound on the
index of some cube-one coset for fixed k and fixed
number r of translates in the cover. Otherwise take an
ultraproduct of groups with those bounds but with no
cube-one coset of index at most the sequence index.
The stability bound and the r-translate cover transfer.
The fixed finite-index coset obtained by the argument
is first-order expressible: quantify the parameters in
the Boolean combination defining U, assert the subgroup
and finite-index conditions, and assert that the coset
is cube-one. These assertions transfer back to almost
all factors and give the contradiction.

## Three cube-one translates can have unbounded half-graphs

Let P be the nonabelian Heisenberg group over the field of
order three, which has exponent three. Put
N = direct sum of countably many copies of P³ and
G = N ⋊ <s>, where s has order three and cyclically
permutes the three entries in each copy. This is a
locally finite 3-group. Since N has exponent three
and index three, the three equations
(x s^i)³ = 1 for i = 0,1,2 cover G: some x s^i
belongs to N.

The translate family of T = {x : x³ = 1} is nevertheless
unstable. Use the cycle convention such that, for a
coordinate z = (z_1,z_2,z_3), the first coordinate in
the cube of z s is z_1 z_2 z_3. The other coordinates
are cyclic rotations of the same product, so it
suffices to test this first one. Take noncommuting
u,v in P and put a = (u,1,u^(-1)) and
b = (1,v,v^(-1)). The norm is 1 on a and b,
and it is u v u^(-1) v^(-1) ≠ 1 on ab.
These identities were also checked using the
explicit Heisenberg multiplication over the field
of order three.

For any k choose elements x_i in N, with a in
coordinates j < i among the first k coordinates
and 1 elsewhere. Let y_j be the element whose base
has b only in coordinate j and whose action label
is s. Then (x_i y_j)³ = 1 exactly when i ≤ j.
Indeed the cube test on every other coordinate
uses a or 1, while coordinate j uses b or ab.
The predicate written with the product in the
opposite order has the same truth value since
x_i y_j and y_j x_i are conjugate. These are
half-graphs of every finite size. Truncating to
the first k copies gives finite 3-groups with the
same three translates and with half-graphs of
size k. Thus a bound on the number of translates
alone does not enforce local stability, even
though the example already has a cube-one
subgroup of index three.

## Two cube-one translates in a 3-group give a uniform identity

Suppose G is a 3-group and
x³ = 1 or (xa)³ = 1 for every x in G.
Restrict to the finite cyclic subgroup generated by a.
Its cube-one subgroup and one of its translates cover
it, so that subgroup has index at most two. The index
is a power of three and hence is one. Thus a³ = 1.

If x³ ≠ 1, then (xa)³ = 1 by the cover, and
(xa^(-1))³ = 1 by applying the same cover to xa^(-1):
the alternative would be x³ = 1. Write α for
conjugation by a. Expanding these two cube equations
gives
x α(x) α²(x) = 1 and x α²(x) α(x) = 1.
Therefore α(x) and α²(x) commute, and applying α
successively shows that all three orbit elements
commute. The norm of x³ then equals the cube of the
norm of x and is 1. It is also 1 when x³ = 1.
Consequently
`(x³a)³ = 1`
is a global positive identity. This uses no finiteness
of the group beyond the orders being powers of three.

More generally, if all shifts of a cube-one cover lie
in one cyclic subgroup C, then restriction to C gives
[C : C[3]] ≤ r, where r is the number of shifts.
For the two-translate theorem, the first translate
can always be absorbed by translating the variable,
so only the one cyclic shift a remains. The proof
does not extend directly to three unrelated shifts:
one no longer has the two opposite norms for each
input which is not cube-one.

## Two shifted cubic equations with arbitrary targets

The target-removal argument admits a sharper translate
count. Suppose the discarded solution sets lie in k
right cosets H_i a_i of infinite-index subgroups.
Choose k+1 elements f_j in different left cosets of
each individual H_i. This is possible successively:
the finitely many forbidden left cosets of infinite-index
subgroups cannot cover a locally finite group, as seen
by counting in a finite subgroup with all corresponding
indices greater than the number of forbidden cosets.
For each fixed i, the right translates by a_i of
the left cosets f_j H_i are pairwise disjoint.
Consequently any point lies in at most k of the
k+1 translates of the discarded union. Every point
therefore lies in some translate of the part covered
by the surviving equations. At most k+1 copies of
those equations suffice.

Now suppose a locally finite 3-group is covered by
two shifted cubic equations with arbitrary targets.
At least one target has finite conjugacy class.
Otherwise both fibers lie in infinite-index cosets
and cannot cover the group. If both targets have
finite conjugacy classes, keep both equations. If
one has infinite conjugacy class, discard its
equation and keep two translates of the remaining
equation by the preceding count. In either case
there are at most two shifted cubic equations and
all targets have finite conjugacy classes. Factor
out their finite normal closure. The quotient has
a two-translate cube-one cover, so the opposite-norm
proof gives a global positive identity there.
Lifting and taking a power that annihilates the
finite kernel gives one on G. This settles the
two-equation shifted cubic case for locally finite
3-groups without an assumption about the targets.

With three shifts, opposite norms are not forced
even in one cyclic shift subgroup. In the finite
wreath product C3 wr C3, let s generate the permutation
of the three base entries. The base has exponent
three, so the three shifts 1,s,s² give a cube-one
cover. But if x lies outside the base and its base
entries have nonzero sum, exactly one of x,xs,xs²
is cube-one. The other two have order nine. This
excludes simply applying the two-shift reasoning
to the non-cube-one inputs of a three-shift cover.

## Three cyclic shifts via a monochromatic progression

Suppose G is covered by the equations (x a^i)³ = 1 for
i = 0,1,2 and a³ = 1. This cover yields a global positive
identity even when there is only one cube-one element in
a coset of <a>. Choose M so that any three-coloring of
1,...,M has a monochromatic three-term arithmetic
progression, and set D = 3M!.
[Finite van der Waerden theorem](https://faculty.sarkara.wwu.edu/VdW.pdf).

For a fixed input x, color its powers by covering
equations and choose a progression j,j+t,j+2t of the
same color i. Put z = x^t and y = x^j a^i. Then
y³ = (zy)³ = (z²y)³ = 1. With U = yzy^(-1) and
V = y²zy^(-2), the last two equations give
zUV = 1 and z²U²V² = 1. Substituting
V = (zU)^(-1) gives z²U² = (zU)², so z and U
commute. Since x^j commutes with z, it follows that z
commutes with a^i z a^(-i).

If i = 0 the progression implies z³ = 1, so x^D = 1.
For i = 1 or 2, the commutation relation and a³ = 1
imply all three conjugates of z under <a> commute.
Thus in every case the orbit of w = x^D under <a>
is pairwise commuting. Apply the original cover to w.
If w³ = 1, its 3rd power is the identity. Otherwise
one of the two nontrivial shifts has cube one.
Both nontrivial norm words agree on w because its
orbit elements commute. The norm on w³ equals the
cube of the norm on w. Therefore in both cases
`(x^(3D) a)³ = 1`
is a global positive identity. This proves the
three-shift case for the full order-three cyclic
coefficient subgroup, with no local finiteness
assumption on G.

The progression calculation also gives a constraint
for independently twisted cubic equations. Write an
equation as P(x) = x α(x) β(x) = b. Normalize around
g = x^j when a progression is covered by that equation.
The shifted normalized left side at z^k is a product
z^k U^k V^k, with
U = (inn(g) α)(z) and V = (inn(g α(g)) β)(z).
For k = 1,2 the product is 1. The same cancellation
shows [z,U] = 1, hence [z,α(z)] = 1 since g is a power
of x. Thus any finite cubic cover forces, on a fixed
power of each x, at least one of the first-prefix
automorphisms to commute with that power's value.
This disjunction does not give a single global
polynomial for arbitrary coefficient pairs.

## Arbitrary twisted cubics in an action of order two or three

The progression argument gives two untwisted commutation
relations, even for an arbitrary target. Write a covering
equation as A(x) B(x) C(x) = b for automorphisms A,B,C.
For a same-color progression with initial input g = x^j
and step z = x^t, normalize by its value at g. The
first two factors at step z are A(z) and
A(g)B(z)A(g)^(-1). The degree-three calculation shows
that these commute. Since A(g) commutes with A(z),
it follows that A(z) commutes with B(z).
Rotate the equation to the equivalent equation
B(x) C(x) b^(-1) A(x) b = b.
The very same progression is monochromatic for this
equation, so B(z) commutes with C(z) as well.
If b is central, a second rotation gives commutation
of C(z) with A(z). In the general case that rotation
only gives commutation with b^(-1) A(z) b.

Now suppose the automorphisms in all the cubic
equations lie in a common cyclic action of order two
or three. Set D = 3M!, where M is a three-term
van der Waerden bound for the number of equations.
For any input x choose a monochromatic progression.
If its equation has three identical automorphisms,
the progression gives z³ = 1, hence x^D = 1. Otherwise
some adjacent pair of the three automorphisms differs.
By the preceding argument, two distinct orbit values
of z commute. In an action of order two or three that
forces the entire orbit to commute, by translating the
pair by powers of a generator. Therefore the orbit of
x^D is abelian for every x. The uniform orbit polynomial
from the cover kills each such abelian orbit subgroup.
Composing it with x ↦ x^D yields a global positive
identity. This allows independently chosen twists and
arbitrary targets without any local finiteness hypothesis.

## Commutation graphs and cubic actions of order four or five

For a fixed power w obtained from a monochromatic
progression, index its orbit values by the marked
coefficient group H. If adjacent labels A,B in the
selected cubic word give commuting orbit values,
their left translates by H do too. When the target
is central the same is true of the third pair.
In an abelian cyclic action the resulting graph is
therefore generated by the differences of those
labels, up to sign. If every possible selected
equation supplies all nonzero differences up to
sign, the orbit of w is abelian and the uniform
orbit polynomial kills it. In particular this
works for cyclic actions of order four or five
when each equation has central target and three
distinct labels. On the cycle of order four or
five no triple of vertices has all pairwise
differences in just one unsigned difference class.

A distinct argument handles arbitrary targets in a
cyclic action of order four when every cubic
equation uses labels of both parities. The
progression for any input supplies an adjacent
odd difference in its selected equation. The
orbit values at every odd difference commute,
by translating the pair and exchanging endpoints
as needed. Let U be the subgroup generated by
the orbit, and let U_0 and U_1 be generated by
its even and odd orbit values, respectively.
They commute with one another, are normal in U,
and generate U. Modulo Z(U) their images give a
direct product: an element of either factor in
the other factor's image centralizes both factors
and is therefore trivial in the quotient.
The coefficient action preserves or exchanges the
two factors according to parity.

Restrict the original cover to U_0 and project it
into U/Z(U). Every equation with any solution
has target in U before projection. Since it uses
both parities and has degree three, one projected
component of its left side involves just one
automorphic image of the input. That component
determines the input in U_0/Z(U_0), so this
projected equation has at most one solution
there. As the equations cover the whole factor,
its size is at most r. The same holds for U_1.
Thus w^(r!) belongs to Z(U), uniformly in the
orbit. The uniform orbit polynomial kills the
H-invariant abelian subgroup Z(U), giving one
global identity after first substituting x^D
and then taking the r!-th power.

The key extra step in the order-four case is
the singleton component in the projected
cover. Cross-parity commutation alone would
only identify U as a central product of two
two-generator groups, without bounding their
derived lengths.

## Joining concentrated and split cubic equations

For a torsion group of odd element orders, a cubic
equation using at most two distinct automorphisms
has a useful strengthening of the progression lemma.
On a same-color progression with step z, write
u = A(z) and v = B(z) for the two possible images.
They commute by the adjacent-pair argument. If the
repeated automorphism occurs in adjacent positions,
the shifted equation at step z immediately gives
u²v = 1 or uv² = 1 after removing the initial
conjugation. For the other pattern A,B,A, put
g = x^j for the initial input. After conjugating
the shifted equation by A(g)^(-1), it is
u v B(g) u B(g)^(-1) = 1.
Conjugation by B(g) fixes v and sends u to
u^(-1)v^(-1). It therefore acts as an involution
on the subgroup generated by u,v. Its order also
divides the odd order of B(g), so it fixes u and
u²v = 1. If all three automorphisms are equal,
the progression gives z³ = 1. Thus the original
left side has value 1 at z and at every power of z
in all these cases, regardless of its original target.

Now let H be a finite abelian marked action and
K a subgroup of order two or three. Call an
equation concentrated if its three labels belong
to one coset of K. Suppose each concentrated
equation uses at most two distinct labels, and
each other equation supplies, by the progression
commutations, every difference outside K.
Then a cubic cover on an odd-torsion group gives
a global positive identity under these hypotheses.

For each concentrated equation, apply its first
automorphism's inverse to the left side to obtain
a normalized polynomial P_i with labels in K.
Use D = 3M! as before and define R to be the
composition of x ↦ x^(r!) and all maps
x ↦ P_i(x^(r!)), applied after x ↦ x^D.
The formula for R depends only on the cover.
For each original input choose a monochromatic
progression and put w = x^D.

If the selected equation is concentrated, the
previous calculation gives P_i(w) = 1. The
K-orbit subgroup of w is abelian: if the selected
equation uses two labels, translating the
commuting pair by K gives all pairs, and if it
uses just one then w = 1. On this abelian subgroup
the polynomial maps in R commute, being sums
of automorphisms from the cyclic group K on the
abelian group. Thus R(w) = 1.

Otherwise let U be the subgroup generated by the
H-orbit of w. The selected commutations give
commuting factors indexed by H/K, whose images
form a direct product modulo Z(U), as in the
order-four argument. On one input factor of this
quotient, each nonconcentrated equation has a
singleton component and consequently at most
one solution. Replace such a solution set by a
linear equation (or omit it if empty). Each
concentrated equation, after applying the inverse
of its first label, gives a cubic cover equation
on the input factor with labels in K. Thus each
factor is covered by at most r cubics and linears
with that common cyclic action. The progression
lemma for the action of order two or three
makes the K-orbit abelian after x ↦ x^D.
The linear exceptions cause no difficulty since
a progression on a singleton forces z = 1.
The subsequent composition in R is precisely
the uniform abelian-orbit polynomial, allowing
extra maps if some projected equations were
empty. Thus R(w) lies in Z(U), and the original
uniform orbit polynomial kills Z(U). This last
composition kills both progression cases.

For example, take H elementary abelian of order
nine and any line K. Outside the concentrated
equations, one may use triples in three different
cosets of K that are noncollinear and whose targets
are central. Their three pairwise differences up
to sign are exactly the three directions outside K,
and are all supplied by the progression lemma.

## Three distinct cubic labels need not homogenize

Suppose a cubic equation with central target covers
x^j, x^(j+t), x^(j+2t). Put z = x^t and let u,v,w be
the three ordered automorphic images of z. The
progression argument gives pairwise commutativity.
Writing θ for conjugation by the image of x^j under
the middle automorphism, the normalized equation also
gives u v θ(w) = 1. Thus the original normalized
left side on z is w θ(w)^(-1), and θ^t fixes w since
the corresponding conjugating element is a power of v.
If x has p-power order and v_p(j) ≥ v_p(t), the image
of x^j lies in the cyclic subgroup generated by v,
which centralizes w. In this case the cubic does
homogenize on z. The condition holds in particular
when t is prime to p. A monochromatic progression
from an arbitrary coloring need not have this
valuation property.

There is an exact finite 3-group example showing that
the valuation issue cannot simply be dropped. Let
A and B be upper unitriangular 6-by-6 matrices over
the field of order three with the following
nonzero strict upper-triangular entries, written
as triples (row, column, value):
- A: (1,2,2), (2,3,2), (2,5,1), (3,5,2), (4,5,2), (4,6,2).
- B: (1,4,1), (2,3,2), (2,4,1), (3,5,1), (4,5,2), (4,6,2), (5,6,1).

Direct matrix multiplication gives
A^n B^n = (AB)^n for n = 1,4,7, while
A³ B³ (AB)^(-3) = 1 + E_(1,6). In the
semidirect product of three copies of this
unitriangular group by the cyclic rotation s
of order three, put x = (A,B,(AB)^(-1)).
Then (x^n s)³ = 1 for n = 1,4,7, but
(x³s)³ ≠ 1. So even a cube-one equation with
central target and the three distinct labels of
one cyclic action does not necessarily
homogenize on the progression step. This
example concerns a single progression, not
a cover of the entire ambient group.

## Bounding the cubic defect in a two-generator subgroup

In the central-target progression calculation, write
a for the image of x^j under the middle automorphism,
w for the image of x^t under the last automorphism,
and n for the normalized cubic value at x^t.
We have n = w a w^(-1) a^(-1), and [a^t,w] = 1.
Thus the defect is a commutator in J = <a,w> and
a^t is central in J. In particular
`(n a)^t = a^t`, by telescoping the conjugations
of w, whether or not J is nilpotent. This is a
two-sided positive equality in the original input
and its automorphic images, though its right side
still depends on the input.

If J is nilpotent of class at most c, then
n^(t^(c-1)) = 1. In each lower central factor
of J of weight at least two, the simple commutators
in the two generators generate, and any nontrivial
one involves a. Replacing that occurrence by a^t
makes the commutator trivial, so multilinearity
gives exponent dividing t in each of those
factors. Starting in the commutator subgroup,
c-1 successive t-th powers therefore kill n.

As the three images of z = x^t commute, taking
a common multiple of the relevant t^(c-1) as an
extra power of z kills the normalized cubic value.
With a progression bound M and a uniform bound c
on the classes of these particular two-generator
subgroups, (M!)^c is one fixed input exponent
that includes both the step t and its required
extra power. Thus a central-target cubic cover
under this two-generator bound can be homogenized
on a fixed power of the input. The estimate
does not impose a bound on the nilpotency class
of the full coefficient orbit subgroup.

The isolated defect relations alone do not allow
replacing the nilpotency class bound by a derived
length bound. In C_(3^m) wr C3 let w generate one
base coordinate and let a cyclically permute the
three coordinates. Then a³ = 1, all conjugates of
w commute, and n = w a w^(-1) a^(-1) has order 3^m.
These groups are metabelian and satisfy the
two-sided relation (na)³ = a³. This does not show
that the extra relations of a full cubic cover can
hold with such defects.

## Unique covering equations on abelian quotient fibers

Consider an ordinary positive cover of G by r equations
of one common positive degree d, allowing arbitrary
intervening coefficients and targets. Let A be the
abelianization of G. After normalizing each equation,
its projection to A has the form x^d = b_i. The nonempty
projected solution sets are cosets of A[d], and these
cosets cover A. In particular q = [A : A[d]] is finite
and at most r.

If one coset is represented by exactly one projected
equation, then every element of its full preimage in G
satisfies that equation. Indeed every such element is
covered, and the abelianization rules out all other
equations. The preimage is a coset of a normal subgroup
of index q. Substituting a representative times x^(q!)
gives a global positive identity. In particular this
works whenever q > r/2, by counting how many covering
equations can project to the same coset. Empty projected
fibers and repeated equations cannot defeat this count.

This gives a necessary condition for a common-degree
counterexample: every coset of A[d] must occur at least
twice among its projected equations. Hence
[A : A[d]] ≤ floor(r/2). For example, an ordinary cover by
at most five cubic equations on a 3-group gives a global
positive identity whenever the abelianization contains
an element of order greater than three. In that case
q is a power of three and is at least three. This
conclusion includes independently twisted cubic words
and requires no information about their progression
defects. The quotient argument does not handle
abelianization of exponent dividing three.

## Unique covering equations on class-two quotient fibers

Let G have an ordinary cubic cover by r equations, and
let Q be any quotient of nilpotency class at most two
whose abelianization has exponent dividing three. Then
x³ is in Q′ and is central. The relation [x³,y] = [x,y]³
shows that Q′ has exponent dividing three. The class-two
product formula for cubes now makes x ↦ x³ a homomorphism
from Q to Q′.

For a normalized cubic, the projected left side is a
product of x and two conjugates of x. Each conjugate is
x times a central commutator with a fixed coefficient.
Each such commutator is itself a homomorphism in x.
Consequently every projected left side is a homomorphism
P_i from Q to Q′, even when the conjugating coefficients
are independent.

Discard projected equations with empty fibers. For each
remaining equation choose an integer k_i no greater than
the dimension of im(P_i) over F3. Choose a linear map
from Q′ to F3^(k_i) whose restriction to im(P_i) is
surjective, by extending a map from that subspace.
Apply it to both sides of the projected equation. Each
resulting test is necessary for the original equation,
and the tests factor through one finite quotient of Q:
the quotient by the intersection of the kernels of the
composed homomorphisms. The fraction of its elements
passing test i is exactly 3^(-k_i). The tests cover the
quotient. If the sum of those fractions is less than
two, some element passes exactly one test. Its full
preimage in G satisfies the corresponding original
equation, since all other equations are eliminated and
the original equations cover G. Substituting a coset
representative times x raised to the factorial of the
finite quotient's order gives a global positive identity.

In particular, at most five nonempty nonconstant
projected equations suffice if there are no constant
true projections. One constant true projection and at
most two nonconstant projections also suffice. Higher
image dimensions allow stronger bounds by taking larger
k_i, including arbitrarily large finite k_i when an
image is infinite dimensional.

For shifted cubes (xa_i)³ = b_i the normalized projected
left sides are all x³. Indeed (xa_i)³ = x³a_i³ in Q.
The nonempty projected fibers therefore have a common
kernel and cover Q. As in the abelian argument, an
index greater than r/2 forces a uniquely represented
fiber. Thus at most five shifted cubics give a global
positive identity whenever such a quotient Q has an
element of order nine. This can apply even when the
abelianization of G has exponent dividing three.

## Restricting cubic tests to an abelian normal subgroup

A related criterion applies when Q is a quotient of G
with an abelian normal subgroup N and Q/N has finite
exponent e. The index of N may be infinite. Fix any
coset gN. On this coset the left side of each normalized
equation has the form P_i(gz) = P_i(g)L_i(z) for z in N,
where L_i maps N to N and is a homomorphism. To see
this, replace each occurrence of the variable by gz
and collect the copies of z on the right. Each is
conjugated by a fixed element made from g and the word's
coefficients. The resulting product of conjugation maps
is a homomorphism because their images are in the
abelian normal subgroup N. This step works for any
positive degree and does not require the same degree in
all equations.

Ignore equations whose projected fibers on gN are
empty. For each remaining equation choose a finite
quotient of im(L_i) of size m_i and apply that quotient
map to the equation for z. These necessary tests factor
through N/K, where K is the intersection of their
kernels in N. They have densities 1/m_i there. If their
sum is less than two, some coset z_0 K passes exactly
one test. The original corresponding equation holds on
the full inverse image of gz_0 K in G. Writing
n = [N:K], every element of Q raised to e n! lies in K.
If h in G lifts gz_0, substituting h x^(e n!) therefore
gives a global positive identity. This uses the
bounded exponent of Q/N to produce the power
substitution even when N has infinite index in Q.

For the next lower central layer one can take
Q = G/γ₄(G) and N = Q′. Here N is abelian, and e = 3
when G has abelianization of exponent dividing three.
In particular, on any one coset, five or fewer
nonempty projected equations give an identity if each
L_i has a nontrivial finite 3-group quotient and all
the surviving tests use those quotients. The maps L_i
can detect variation on that coset even if the whole
equation projects to a constant true test modulo γ₃(G).
The criterion leaves cases where several equations
remain constant on the same coset.

## Constant class-two cubic projections when the derived subgroup has order-nine elements

Let Q be a class-three quotient with abelianization
of exponent dividing three. Use x^a = a^(-1)xa and
[x,a] = x^(-1)x^a. Put N = Q′ and T = γ₃(Q). Triple
commutators have exponent dividing three by
trilinearity on the abelianization. In particular T
has exponent dividing three. The class-three
commutator formulas give
[x³,y] = [x,y]³ = [x,y³], since the correction
terms are triple commutators raised to multiples
of three. These identities also show that N has
exponent dividing nine, since x³ belongs to N and
[N,Q] is contained in T.

Suppose P(x) = x x^a x^c projects to a constant
test with a full fiber in Q/T. Set d = ac. Its
normalized left side has to project to the identity,
so x³ ≡ [x,d]^(-1) modulo T for every x. For
z = [x,y], this gives

    [[x,d],y] = z^(-3) = [x,[y,d]].

The degree-three Jacobi identity in multiplicative
form gives [z,d] = [[x,d],y][x,[y,d]] = z^(-6).
Thus [z,d] = z³ because z^9 = 1. Both sides define
homomorphisms on the abelian group N, so the equality
holds on all of N. On any coset gN, collecting the
variable z in P(gz) gives the homomorphism
L(z) = z z^a z^c = z³[z,d] = z^6. The conjugations
by copies of g and its conjugates cancel in this
collection: conjugating N depends only on the
conjugator modulo N, and the three pairwise crossings
of a z term with a g term contribute [z,g]³ = 1.

Consequently, a cubic cover of at most five equations
gives a global positive identity if Q has an element
of order nine in N. To see this, discard empty tests
in Q/T and let s be the number of constant true
tests. Each of the remaining m ≤ 5 - s nonconstant
tests factors through the abelianization and can be
enlarged to a test of density 1/3 in a common finite
quotient. Choose a coset of N passing at most
floor(m/3) of them, by averaging. If s = 0, the
earlier class-two criterion already applies. If
s ≥ 1, all s constant tests have the same nontrivial
homomorphism z ↦ z^6 on N. Project its image to a
quotient of order three and discard any empty fibers
on the chosen coset. The sum of test densities there
is at most s/3 + floor((5-s)/3), which is less
than two for every s from one to five. The abelian
normal subgroup criterion now yields the identity.

## Separating the constant class-two tests on the abelianization

Keep Q, N and T as above and suppose N has exponent
dividing three. A cubic with a constant true class-two
projection has L(z) = z^6 = 1 on N. Its value in Q
therefore depends only on the class of x in A = Q/N
and lies in T. If that equation is the only one that
can hold on a coset of N, the cover forces it to hold
on the entire inverse image of that coset in G. The
substitution h x³, where h lifts a representative,
already gives a global identity. No finiteness of A
is required.

In particular, suppose exactly two equations have
constant true class-two projections and there are at
most two other nonempty class-two projections. Let U
be the complement in A of those other projected
fibers. If there is no global positive identity,
both constant tests must hold at every point in U.
This forces a useful polynomial constraint when the
two normalized words have the same product d of their
conjugating coefficients. In fact, collecting in class
three gives the exact formula

    P_(a,c)(x) = x³ [x,ac] [[x,a],x] [[x,a],c]^(-1).

Here x x^a x^c = x³ [x,a]^x [x,c],
and [x,ac] = [x,c][x,a]^c. The factors in N
commute, and the correcting triple commutators are
central. For two words with ac = a′c′, the shared
factor x³[x,d] cancels in their ratio. The remaining
ratio, with the fixed targets divided out, is a
T-valued polynomial of degree at most two on A by
trilinearity of the triple commutator. Its quadratic
term in additive notation is [[x,a-a′],x], with
the entries interpreted in A. Thus it must vanish
on U if the cover gives no global identity.

For example, with just one other nonempty projected
fiber, write that fiber as an affine subspace B of
A. If B has codimension at least two, a degree-two
polynomial vanishing off B vanishes everywhere. For
each point of B, take a two-dimensional affine plane
through it transverse to B and sum the polynomial
over the nine points of the plane. The sum is zero
in T, since every monomial of total degree at most
two has sum zero over F3². All eight other points
are outside B. The argument also works if B is
empty, in which case every point was already tested.
Hence in this case any discrepancy of the two
target-adjusted cubic maps, even at a point of B,
forces a global positive identity.

## Quadratic discrepancies supported on hyperplanes

For the two constant class-two tests with the same d
as above, let D be the T-valued target-adjusted ratio
in additive notation. In the absence of a global
positive identity, D vanishes outside the other
nonempty class-two fibers. When the remaining fibers
are hyperplanes, this gives the following exact
constraints on D as a polynomial function.

- For one hyperplane H given by l = 0, with l an
  affine linear functional, D = v(1 - l²) for some
  v in T. Choose l as one affine coordinate. At
  l = ±1 the polynomial in the other coordinates
  is identically zero. Comparing the quadratic,
  linear and constant coefficients leaves only the
  indicated multiple of the hyperplane indicator.
- For two nonparallel hyperplanes l = 0 and m = 0,
  D = v(1 - l²) + w(1 - m²) for v,w in T. Use l
  and m as the first two affine coordinates. On the
  complement, l,m are independently ±1. After
  replacing their squares by 1, each coefficient in
  the remaining coordinates is a linear combination
  of 1, l, m and lm. These four functions are linearly
  independent on the four sign pairs over F3. The
  only terms eliminated by the replacement are the
  two indicated indicators. This reasoning also
  applies in infinite dimension by restriction to
  finite-dimensional slices containing the two
  coordinate directions. The coefficients v,w agree
  across the slices by evaluating on the two
  coordinate axes.
- For two distinct parallel hyperplanes, the
  complement is the third hyperplane l = 0 for an
  affine coordinate l. Vanishing there is equivalent
  to D = l M with M a T-valued affine linear map.
  This follows by writing the polynomial in l and
  setting l = 0.

For one hyperplane or two nonparallel hyperplanes,
the homogeneous quadratic part has polar form with
radical containing the intersection of the direction
spaces of the hyperplanes. In group terms put u equal
to the image of a(a′)^(-1) in A. The quadratic part
of D is [[x,u],x], whose polar form at (z,x) is
[[z,u],x] + [[x,u],z] in additive notation.
Consequently a global positive identity follows if
one can find z tangent to both hyperplanes and an x
for which this sum is nonzero. For one hyperplane,
only tangency to that hyperplane is needed. This is
a test on triple commutators and does not require
searching individual cosets for a discrepancy.

## Removing hyperplane tests that vary along the derived subgroup

Continue to assume N has exponent dividing three.
For every cubic with coefficient product d_i, the
homomorphism on a coset of N is L_i(z) = [z,d_i].
This follows from the same collection formula
z³[z,d_i], without assuming the projection is constant.
Call a hyperplane test varying if this homomorphism
is nontrivial.

Suppose two cubic tests have constant true class-two
projections and there are at most two other nonempty
projected tests. Consider a coset of N outside the
class-two fibers of all the nonvarying other tests.
Only the two constant tests and at most two varying
tests can cover it. If at most one constant test
holds there, the sum of densities after projecting
each varying image to a quotient of order three is
at most 1 + 2/3. The abelian normal subgroup argument
then gives a global positive identity. Therefore in
the absence of such an identity both constant tests
must hold on every such coset.

In particular, their discrepancy is supported only
on the nonvarying other fibers. If both other tests
are varying, a nonzero discrepancy anywhere suffices.
If one is varying and the other is a nonvarying
hyperplane, the discrepancy must be a multiple of
that single hyperplane indicator under the same-d
hypothesis. This tightens the two-hyperplane
constraint even if the fibers intersect.

There is a commutator test for variation in a
hyperplane case. Fix a constant class-two cubic with
coefficient product d, so [N,d] = 1. For the other
cubic put v = d_i d^(-1). Its class-two left side is
[x,v] modulo T. For a hyperplane fiber the image of
this map has order three. Choose b in N representing
a generator and write [x,v] ≡ b^(l(x)) modulo T
for a nonzero linear functional l on A. Jacobi gives
in additive notation on T

    [[x,y],v] = l(x)[b,y] + l(y)[x,b].

Since commutators generate N, v centralizes N exactly
when b commutes with all lifts of ker(l). For one
direction take x in the kernel and y with l(y) = 1
in the formula. For the converse write both x and y
in A as multiples of a fixed vector with l = 1 plus
kernel vectors. The two remaining terms cancel.
The choice of lift is immaterial because N is
abelian. This determines from the group relations
which hyperplanes can support a discrepancy.

## A nonvarying hyperplane can support a discrepancy

For a single nonvarying hyperplane, write its equation
as l(x) = b with l linear. If a nonzero discrepancy
is supported there, its homogeneous quadratic part
is a nonzero multiple of l(x)². Since [[u,u],u] = 1,
evaluating that quadratic part at u forces l(u) = 0.
Thus the coefficient difference must be tangent to the
hyperplane. This condition can actually occur.

Work in the subgroup Q of UT₄(F3) generated by
A = I + E₁₂ + E₃₄ and B = I + E₂₃. Set C = [A,B]
and t = [C,A]. Matrix multiplication gives
C = I + E₁₃ - E₂₄ + E₁₄ and t = I - E₁₄.
The derived subgroup is generated by C and t, has
exponent three, and commutes with B. Modulo T = ⟨t⟩,
the map x ↦ [x,B] is C raised to l(x), where l is the
A-coordinate on the abelianization and l(B) = 0.
Thus the cubic with conjugating coefficients B and
1 has a nonvarying class-two fiber l = 0 at target 1.

Now compare x x^B x^(B^(-1)) with x³. Both left sides
project to the identity modulo T, so choosing central
targets keeps their class-two tests constant true.
Their ratio is [[x,B],x] = t^(l(x)²), since [C,B] = 1.
Choosing targets t and 1, respectively, makes the
adjusted discrepancy t^(l(x)² - 1), supported exactly
on l = 0. This realizes the single-hyperplane
polynomial in the group relations. It does not assert
that the three given equations form a cover. Any
further exclusion of this discrepancy must use more
than the nonvarying condition and the shape of the
two cubic words.

## Full coverage excludes the discrepancy in the matrix example

In the same matrix group, write a point of A = Q/N
as (l,m) in the basis given by the two generators.
For any cubic with constant true class-two projection,
write (p,q) for the coordinates of a and put d = ac.
The commutator pairing modulo T is the determinant
times C, so the coefficient product d has to lie in
N: cubes lie in T and commutation by d modulo T has
to vanish everywhere. Hence c has coordinates
(-p,-q). The term [x,d] depends only on l, because
N commutes with B. Also x³ = t^(-l²m), by cubing
I plus its strictly upper triangular part. The
collection formula therefore gives the exponent
of t in P_(a,c)(x) as

    -l²m + (lq - mp)l + (lq - mp)p + f(l),

where f(l) is the exponent in [x,d]. Along a line
with fixed l the coefficient of m is
-(l² + lp + p²) = -(l-p)² in F3. Thus the cubic
can take its target at two distinct points of such
a line only when l = p.

Suppose this group is a quotient of a group with
a cubic cover in which exactly two projected tests
are constant true modulo T, and at most one other
projected test is nonempty. The other test has an
affine class-two fiber of at most three points in A.
Outside that fiber, a failure of either constant
test isolates the other one on a whole coset of N,
which gives a global identity upstairs. So in the
absence of a global identity both tests must hold
at all six or more points of the complement. That
complement has at least two fixed-l lines containing
two or more points each. This contradicts the
single-line constraint for either cubic. Hence this
class-three quotient forces a positive identity in
the original group under these cover hypotheses.

## Counting projected tests in the rank-two matrix quotient

In that quotient, any class-two constant cubic can
hold on at most five points of A. It holds on at
most one point of each of the two lines l ≠ p and
on at most all three points of the line l = p.
Each nonconstant class-two test is possible on at
most three points. Count class-two constant tests
using their actual truth values in Q, which are
constant on each N-coset. Count the other tests
using only their projected fibers in Q/T. Without
a global positive identity every point must be
counted at least twice: a unique counted test would
hold on the whole preimage of that point. With s
constant tests and m other nonempty tests, this
requires 5s + 3m ≥ 18. It excludes every cover of
at most three equations and every cover of four
equations with at most two constant projections.

For three constant tests and one nonconstant test,
if the latter varies on N, each point must pass
at least two constant tests. Otherwise the density
sum on its coset is at most 1 + 1/3 and gives an
identity. But the constants together can contribute
at most fifteen incidences. If the nonconstant test
does not vary, its class-two fiber is a fixed-l
line. Indeed the commutator generator b from the
variation criterion is a nonzero power of C
modulo T, and the centralizer of b on A is exactly
the B-direction. Thus on the two other fixed-l
lines the three constant tests must contribute at
least six incidences per line. If k tests have that
line as their favored line p, their contribution is
at most 3 + 2k. Each of the two lines therefore
needs at least two favored tests, impossible with
only three tests. This excludes the three-constant
case as well. For covers of at most four cubics,
only the case where all four projections are
constant true can avoid the identity in this quotient.

## Four constant cubics can cover the matrix quotient twice

The residual four-constant case really can defeat the
unique-fiber argument. In the fixed-line formula,
write f(l) = rl, since d belongs to N. Every r is
available by setting d = C^(-r). Choose
a = A^p B^q, c = a^(-1)d, and the target
t^(2p²q+rp). The entire favored line l = p passes
the test. For l ≠ p the unique passing point is

    m = q + r/(l-p).

Indeed subtracting the target from the fixed-line
formula factors the difference as
(l-p)(q(l-p) + r - (l-p)m) over F3.
The two isolated points can therefore be specified
independently by solving for q and r.

For an explicit double cover take (p,q,r) equal
to (0,0,0), (1,1,0), (2,2,0), and (0,0,1).
Each of the first three tests covers the whole
line l = p and the points m = p on the other
two lines. On each line l, they cover every point,
with only the point m = l covered just once.
The fourth test covers the whole line l = 0 and
the points m = l on the other two lines because
1/l = l in F3 for l ≠ 0. Each point now passes
at least twice, with (0,1) and (0,2) passing three
times and all other points passing twice. All four equations
have constant true class-two projections and proper
solution sets in the matrix quotient. The example
shows exactly where this quotient's unique-fiber
argument stops. A lift to a group without a positive
identity would require additional work.

## Lifting a twice-covered fiber through an abelian 3-group

Let K be an abelian normal 3-subgroup of G and Q = G/K
have finite exponent e. Suppose a cover of G projects
to a cover in which some point of Q passes at most two
tests. On the full preimage gK of that point, each of
the surviving equations either has an empty solution
set or cuts out a coset of a kernel in K. This follows
by collecting the variable z in the normalized word
at gz, with no centrality assumption on K.

Two proper such cosets cannot cover K. For a direct
count, for each proper kernel choose a transversal
of three distinct cosets. This is possible because
a nontrivial quotient of an abelian 3-group has at
least three elements, even if it has no finite
quotients. Choose one element uniformly from each
transversal and add the two independently sampled
elements. By conditioning on the sample for the
other kernel, the probability of hitting a specified
coset of either kernel is at most 1/3. Their union
has probability at most 2/3. Thus one of the original
equations holds throughout gK. Substituting g x^e
in that equation gives a global positive identity.

In particular, for the four-cubic matrix example a
lift of its actual cover to an extension by an
abelian 3-group must have an equation holding on an
entire quotient fiber. Any point covered twice in the
example can be used, and one can take e = 9. This is
stronger for these specific covers than existence
from solvability, since it identifies where one of
the lifted equations is constant and gives a specific
input power. In the central case the result is even
more rigid: on any fiber all cubic tests have the
same homomorphism z ↦ z³. A twice-covered fiber forces
the common image to have at most two elements, hence
K has exponent dividing three. In that case each
lifted test is constant along every fiber, and at
least one holds throughout each fiber.

## Twice-covered fibers with residually solvable kernels

Let G/K have exponent dividing e, and suppose at most
two equations can cover gK. Assume each derived
section K^(j)/K^(j+1) is an abelian 3-group of
bounded exponent t_j, with K^(0) = K. If G has
no global positive identity, then both equations
hold throughout gK modulo every K^(j).

For the induction, take any coset hK^(j) inside
gK, and project the two equations to G/K^(j+1).
Their solution sets on the coset are empty or
cosets of homomorphism kernels in the abelian
section. The transversal count above implies
that one test is true on the whole projected
coset. If the second test fails at some point,
choose a lift a of that point. All elements of
G raised to

    E_j = e · t_0 · t_1 · … · t_j

belong to K^(j+1), by successive powering down
the sections. Therefore a x^(E_j) always fails
the second test. No other original equation can
hold there, since the substituted value stays
in gK. The first equation must hold on this
substitution in G itself, a global positive
identity. This proves that under the no-identity
assumption both tests hold modulo K^(j+1) on
every such coset. The same argument works if
only one equation could cover gK, in which
case substituting g x^e already suffices.

If the derived series has trivial intersection,
under the no-identity assumption both equations
hold throughout gK in G, and g x^e supplies the
identity after all. More generally, it suffices
that K admit a separating family of subgroups L
normal in G for which K/L is a solvable 3-group
with bounded exponent on each derived section.
Apply the induction modulo each L, using the
original equations and the original cover to
deduce the identity whenever a test fails.
If no identity has arisen, the two words agree
with their targets modulo every L and hence in G.
In particular, a finitely generated residually
finite 3-group kernel in the sense of separation
by finite 3-group quotients has such a family:
intersect all subgroups up to each given finite
3-power index that are kernels of 3-group
quotients. There are finitely many at each
bound, their intersection is characteristic,
and the resulting quotient is a finite 3-group.

## Positive substitutions replace the exponent bounds

The twice-covered-fiber induction needs no exponent
bound on the abelian sections. At each finite stage
construct a positive word S_j with constants whose
values lie in K^(j). Start with S_0(x) = x^e. Given
S_j, restrict the same two covering equations to
gK^(j) and project to G/K^(j+1). The transversal
count again supplies one equation W(y) = b that
holds modulo K^(j+1) throughout that coset. Then

    S_(j+1)(x) = W(g S_j(x)) b^(-1)

is a positive word with values in K^(j+1). Its
degree is positive, since each covering word and
the preceding substitution have positive degree.

For any a in gK, if one of the two equations fails
at a modulo K^(j+1), it fails on all inputs
a S_(j+1)(x). The original cover then forces the
other equation on those inputs in G, producing a
global positive identity. If this never happens,
both equations hold throughout gK modulo every
finite derived term. A trivial intersection again
forces them to hold throughout gK in G. The same
proof works for a separating family of normal
quotients of K with solvable 3-group images, with
no restrictions on their exponents. In fact the
abelian sections need only have no quotients of
order two: every proper kernel then still has
index at least three. More generally the same
argument works with r surviving tests when every
nontrivial section quotient has at least r+1
elements, by choosing r+1 representatives for
each proper kernel in the transversal count.

## A nonabelian section that needs four projected cubics

Suppose a normal section is isomorphic to A5 and
the conjugations on it are induced by permutations
in S5. On a coset of the section a normalized cubic
becomes a test on z z^a z^c, with a,c in S5. This
follows by collecting the three variable occurrences
and applying the inverse of the first conjugation
to the variable. In A5 the largest fiber has size 21.
Every fiber of size greater than five is a translate
of the cube-one set, and three such translates cover
at most 48 elements. Hence three projected tests
cannot cover the section: if any is small the total
is at most 5 + 21 + 21 = 47, and otherwise the union
bound is 48. A cover with at most three surviving
tests on a quotient fiber therefore cannot have an
A5 section of this kind immediately below it.

Here is an exhaustive check. Permutations are stored
as their images of 0 through 4, and composition
applies the right factor first.

```python
from collections import defaultdict
from itertools import combinations, permutations, product

S = list(permutations(range(5)))
A = [p for p in S if sum(p[i] > p[j] for i in range(5)
                        for j in range(i + 1, 5)) % 2 == 0]

def mul(p, q):
    return tuple(p[i] for i in q)

def inv(p):
    return tuple(p.index(i) for i in range(5))

index = {p: i for i, p in enumerate(A)}
mult = [[index[mul(p, q)] for q in A] for p in A]
actions = [[index[mul(inv(a), mul(x, a))] for x in A] for a in S]

cube_one = [x for x in A if mul(mul(x, x), x) == A[0]]
translates = {sum(1 << index[mul(x, y)] for y in cube_one) for x in A}
assert len(cube_one) == 21 and len(translates) == 60

large = set()
for a, c in product(actions, repeat=2):
    fibers = defaultdict(int)
    for x in range(len(A)):
        fibers[mult[mult[x][a[x]]][c[x]]] |= 1 << x
    large.update(mask for mask in fibers.values() if mask.bit_count() > 5)
assert large == translates
assert max((a | b | c).bit_count() for a, b, c in combinations(large, 3)) == 48
assert any((a | b | c | d).bit_count() == 60
           for a, b, c, d in combinations(large, 4))
```

Four shifted cubics do cover A5 by the last check,
so the exclusion at three surviving tests is sharp.

## Factor permutations make cubic fibers small

Consider a section that is a direct power of A5,
with each conjugation permuting the factors and
applying coordinate automorphisms induced by S5.
For a normalized cubic z z^a z^c, call the test
factor-preserving if both actions preserve each
factor. Otherwise some output coordinate receives
its three entries from at least two distinct input
coordinates. One input coordinate occurs exactly
once in this output. With all other inputs fixed,
the output is a bijection of that remaining input:
it is an automorphism followed by left and right
multiplication by fixed elements. The fraction
passing this one output condition is exactly 1/60.

To count a family of tests together, fix a coordinate
on which to test all factor-preserving equations.
For each remaining equation choose an output as above
and include its at most three input coordinates.
Choose the finitely many selected input entries
independently and uniformly in A5, and put the
identity in all other coordinates. Every original
solution must pass the selected output condition
for its equation. This works also for an infinite
direct power, since the finite sample consists of
elements supported on the selected input coordinates.

For up to three factor-preserving tests the union
on the selected coordinate has size at most 48,
by the single-factor analysis. For up to two, the
simpler bound of 42 suffices, and for one it is 21.
For each test that permutes factors, the additional
fraction covered is at most 1/60. A cover with up
to three tests is therefore impossible, and a
cover with four tests requires that all four
preserve every factor. For example, with three
factor-preserving tests and one other, the total
fraction is at most 49/60. No transitivity or
bound on the number of factors is needed.

For a section with at least two factors there is a
stronger bound for small covers. Test a
factor-preserving equation on two different
coordinates. Those conditions are independent and
the common passing fraction is at most (21/60)².
Equations that permute factors still have the
stronger 1/60 bound. The sum for up to eight
equations is at most 8(21/60)² = 49/50. Hence
two or more factors already exclude covers of
up to eight cubics.

For a general finite cover of r cubics, choose k
output coordinates of any particular test. Each
condition depends on at most three input
coordinates, and each input is used by at most
three output conditions, since each occurrence
is permuted bijectively. Greedily choose conditions
with disjoint input sets. Each selected condition
removes at most six others, so at least ceil(k/7)
are selected. They are independent on uniform
inputs and each passes with probability at most
21/60. The sampled input coordinates can again
be united across all tests. Consequently a cover
requires r(21/60)^ceil(k/7) ≥ 1 for every k up
to the number of factors. In particular no finite
cubic cover is possible on an infinite direct
power with actions of the stated form. The same
count applies to the restricted direct sum,
because the sample uses only finite supports.

## Four cubic tests cannot cover a GL₃(F2) section

Let the normal section be GL₃(F2) and assume the
conjugations on it are generated by inner actions
and inverse transpose. The same coset normalization
reduces each projected test to a fiber of
x α(x) β(x) for two such actions. Exhaustive
enumeration gives fiber sizes 1, 2, 3, 4, 5, 8, 9,
and 57. All size-57 fibers are translates of the
cube-one set. At most 131 elements lie in the union
of three such translates, and at most 156 in four.
Thus four tests cannot cover the 168 elements.
Indeed any family of at most five tests with a
fiber of size at most nine cannot cover: four
large fibers plus nine points give at most 165,
and at most three large fibers plus two small
ones give at most 149. These checks use only the
specified action family.

The certificate below encodes each binary matrix by
its three rows, each represented by a bit mask.

```python
from collections import defaultdict
from itertools import combinations, product

def mul(a, b):
    return tuple(
        (b[0] if row & 1 else 0)
        ^ (b[1] if row & 2 else 0)
        ^ (b[2] if row & 4 else 0)
        for row in a
    )

def transpose(a):
    return tuple(sum(((row >> i) & 1) << j for j, row in enumerate(a))
                 for i in range(3))

group = [rows for rows in product(range(1, 8), repeat=3)
         if len(set(rows)) == 3 and rows[0] ^ rows[1] ^ rows[2]]
index = {g: i for i, g in enumerate(group)}
one = index[(1, 2, 4)]
mult = [[index[mul(a, b)] for b in group] for a in group]
inverse = [row.index(one) for row in mult]
dual = [index[transpose(group[i])] for i in inverse]
actions = [[mult[mult[inverse[a]][x]][a] for x in inputs]
           for a in range(len(group)) for inputs in (range(len(group)), dual)]


cube_one = [i for i in range(len(group)) if mult[mult[i][i]][i] == one]
translates = {sum(1 << mult[a][x] for x in cube_one)
              for a in range(len(group))}
assert len(group) == 168 and len(cube_one) == 57

sizes = set()
large = set()
for a, c in product(actions, repeat=2):
    fibers = defaultdict(int)
    for x in range(len(group)):
        fibers[mult[mult[x][a[x]]][c[x]]] |= 1 << x
    for mask in fibers.values():
        sizes.add(mask.bit_count())
        if mask.bit_count() > 9:
            large.add(mask)

assert sizes == {1, 2, 3, 4, 5, 8, 9, 57}
assert large == translates
assert max((a | b | c).bit_count() for a, b, c in combinations(large, 3)) == 131
assert max((a | b | c | d).bit_count()
           for a, b, c, d in combinations(large, 4)) == 156
```

Five large fibers cannot cover either. Translate
the first fiber to the cube-one set itself.
For each choice of another three translates,
pick the least indexed uncovered point. The fifth
translate must contain that point and all the
other uncovered points. Append these lines to the
certificate to check that no such fifth translate
exists. Repeated translates can be ignored because
a four-translate union is already too small.

```python
full = (1 << len(group)) - 1
anchor = sum(1 << x for x in cube_one)
through = [[mask for mask in translates if mask & (1 << x)]
           for x in range(len(group))]
for a, b, c in combinations(translates - {anchor}, 3):
    missing = full ^ (anchor | a | b | c)
    first = (missing & -missing).bit_length() - 1
    assert all(missing & ~candidate for candidate in through[first])
```

Thus at least six cubic tests are required to cover
the section under the specified actions.

## The coefficient pairs producing the large fibers

In both enumerations the large fiber occurs precisely
for the test

    x x^a x^(a²) = a³

with a in the section itself. This is equivalent to
(xa^(-1))³ = 1, which explains the translates.
For A5 the bound for all other tests is five; for
GL₃(F2) it is nine. Thus the exhaustive checks
rule out large fibers for independently twisted
cubics outside this specific shifted-power form,
even when both coefficient actions are inner.

To reproduce the classification, use the actions
and multiplication table from either certificate.
In A5, p(a) is the position of A[a] in S, using a
lookup for the permutations of S. In GL₃(F2),
p(a) = 2*a because the two actions for a were
listed consecutively with the inner one first.
Set cutoff to five or nine, respectively.

```python
from collections import Counter

expected = {(p(a), p(mult[a][a]), mult[mult[a][a]][a])
            for a in range(len(mult))}
actual = set()
for i, j in product(range(len(actions)), repeat=2):
    alpha, beta = actions[i], actions[j]
    sizes = Counter(mult[mult[x][alpha[x]]][beta[x]]
                    for x in range(len(mult)))
    actual.update((i, j, target) for target, size in sizes.items()
                  if size > cutoff)
assert actual == expected
```

For inner actions there is also a simple reduction
toward a structural bound. Set y = x a^(-1). The
equation x x^a x^c = b becomes

    y² h y = k,   h = a² c^(-1),   k = b c^(-1) a^(-1).

When k is central, the equation gives h = k y^(-3),
so all solutions lie in the centralizer of h. A
noncentral h then gives a centralizer-size bound.
When h is central the equation is a cube-root test
for k h^(-1); its solutions centralize that target.
This handles the case with a central transformed
coefficient or target. It leaves the case where
both are noncentral and does not by itself give
the sharp enumeration cutoffs.

## A trace bound for inner cubic fibers in SL₂

In SL₂(F_q), the reduction to y² h y = k gives a
uniform bound of 4q when h is nonscalar. Put
t = tr(y), s = tr(yh), u = ts and D = det(uI-h).
Cayley–Hamilton gives y² = ty-I and
yhy = sy-h^(-1), so the equation implies

    (uI-h)y = k + t h^(-1).

For nonsingular uI-h, multiply by its adjugate
and take the trace after multiplying by h.
Writing H = tr(h), K = tr(k) and R = tr(hk),
the resulting equality is

    D s = u R - K + t(2u-H).

Here adj(uI-h) = (u-H)I+h, and h² = Hh-I
gives the simplification in the k term.
For u ≠ 0, multiply by t and use ts = u.
The resulting quadratic in t has nonzero
constant term -Du, so there are at most two
choices of t for each u. Each determines y
by the invertible matrix equation.

For u = 0, the choice t = 0 gives at most one
solution. If t ≠ 0, then s = 0 and the trace
equation gives 0 = -K-tH. This determines t
unless K = H = 0. In that exceptional case
y = -h^(-1)k-t h^(-2), and
tr(h^(-2)) = H²-2 = -2. Taking the trace of y
again gives a linear equation for t with
nonzero coefficient, also in characteristic
two. Thus nonsingular values contribute at
most 2q solutions altogether.

If uI-h is singular, it has rank one because
h is nonscalar, and there are at most two
choices of u. Choose a nonzero left null row
v. The equation requires v k+t v h^(-1) = 0.
Since v h^(-1) is nonzero, this fixes t.
The affine solution space in 2-by-2 matrices
then has dimension two if nonempty, and its
direction consists of the matrices whose
columns lie in ker(uI-h). Trace is nonzero
as a functional on that direction: for a
nonzero kernel column n, the traces of the
matrices n w are w n as w varies over rows.
Hence the trace condition leaves at most q
matrices for each singular u. Combining the
two cases gives the bound 4q.

For scalar h the equation is a cube-root
equation. For a nonscalar target all roots
lie in its matrix centralizer, a space of
dimension two: choose a column v for which
v and its image under the target are
independent, and a commuting matrix is
determined by its value at v. For a scalar
target, Cayley–Hamilton gives
y³ = (t²-1)y-tI. A nonscalar root must
therefore have one specified trace.
For any trace there are at most q²+q
determinant-one matrices: for each first
diagonal entry the other is determined,
and the product of off-diagonal entries is
fixed. That product is zero for at most
two first diagonal entries. Including at
most two scalar roots gives q²+q+2.

Thus for even q ≥ 8, five ordinary cubic
equations cannot cover SL₂(F_q), since five
times max(4q, q²+q+2) is less than q(q²-1).
This applies to a section on which the
coefficient actions are inner. Field
automorphisms are outside this calculation.

## Field-twisted cubics along unipotent cosets in SL₂

Write q = 2^f, and allow each of the three
actions on the variable to be a composition of
an inner automorphism and a field Frobenius.
Let e_1, e_2, e_3 be their Frobenius exponents
modulo f. If they are equal, one common change
of variable removes the field action and the
inner trace bound applies.

Otherwise partition the group into cosets of
the upper unipotent subgroup, with input
g U(t), where U(t) = I + t E₁₂ and t is in
F_q. On any such coset the cubic left side,
after moving its constant factors to the left,
is a constant matrix times

    (I + t^(2^e_1) N_1)
    (I + t^(2^e_2) N_2)
    (I + t^(2^e_3) N_3),

where the N_i are fixed nonzero square-zero
matrices. Each comes from a conjugate of
E₁₂. Replacing t by a Frobenius power cyclically
shifts the three exponents modulo f without
changing the number of solutions. Shift them
so the first distinct exponent after a largest
cyclic gap is zero. Then the largest exponent
is at most f minus that gap.

In these coordinates the displayed product is
a nonconstant polynomial matrix. If the lowest
exponent occurs only once, its coefficient
is a nonzero N_i. If it occurs twice, the
coefficient is the sum of those two matrices.
If that sum vanishes, the two factors coincide
and are involutions at every t. They either
cancel or conjugate the third factor, according
to their positions. At any nonzero t the
resulting product is then different from the
identity, although it equals the identity at
zero. This also proves nonconstancy in the
cancellation case.

Consequently any fixed target has at most
D = sum_i 2^e_i preimages on the coset, using
a nonconstant matrix entry for the root bound.
If two exponents coincide, the largest cyclic
gap is at least ceil(f/2), so for f ≥ 7 the
fraction D/q is at most 3/16. If the three
exponents are distinct, the gap is at least
ceil(f/3), and they start at zero with the
two highest exponents at least one apart.
For f ≥ 7 this gives

    D/q ≤ 1/q + (3/2) · 2^(-ceil(f/3))
        ≤ 1/128 + 3/16 < 1/5.

The same fractional bounds hold globally
by summing over cosets. Combined with the
inner trace bound, this excludes a cover by
five cubics on SL₂(F_(2^f)) for every f ≥ 7
with actions of this form, including mixed
field and inner actions.

## Collisions on unipotent cosets resolve the small field degrees

For any two distinct parameters t and s on a
unipotent coset, set T_i(t) = I + t^(2^e_i) N_i
as above. In characteristic two these are
involutions and T_i(t)T_i(s) = T_i(t+s).
If the two three-factor products agree,
rearrangement gives

    T_1(t+s) = T_2(s) T_3(t+s) T_2(t).

Take traces and cyclically combine the two
factors with index 2. The trace of the left
side is zero, so

    (t+s)^(2^e_2 + 2^e_3) tr(N_2 N_3) = 0.

The scalar is nonzero. Taking inverses of
the original products and reversing the
indices gives tr(N_1 N_2) = 0 as well.
For nonzero square-zero matrices of size two,
trace of the product is zero exactly when
their kernel lines coincide. Indeed if n_i
spans that line, then N_i maps a column v
to c_i det(n_i,v)n_i with c_i nonzero,
and the product trace is, up to sign,
c_i c_j det(n_i,n_j)². Thus a collision
forces all three kernel lines to coincide.

Moreover the first two transported lines
coincide on only a 1/(q+1) fraction of
cosets. To see this, before moving constant
factors to the left, write the product at
g U(t) as

    M_1 T'_1(t) M_2 T'_2(t) M_3 T'_3(t),

where M_i is the image of g under action i
and T'_i has kernel line L_i for its
nilpotent part. After transport, the first
two lines coincide exactly when M_2 L_2 = L_1.
As g ranges uniformly, M_2 ranges uniformly
over SL₂, which acts transitively on the
q+1 lines. The condition is constant on
g U, since action 2 sends U to a subgroup
fixing L_2.

On the other cosets every target has at most
one preimage. On an exceptional coset where
a collision occurs, all three nilpotent
matrices are scalar multiples of one matrix
and their pairwise products vanish. The
condition on t is then a scalar linearized
polynomial equation. For unequal exponents,
this polynomial is nonconstant: at least
one exponent occurs once with a nonzero
coefficient. Shift the exponents by a
common Frobenius as before. In degree f=3
the largest resulting exponent is at most
two, so there are at most four roots.
Therefore at q=8 the overall fiber fraction
is at most (8+4)/(8·9) = 1/6. For q≥16
even the trivial bound of q roots on
exceptional cosets gives an overall fraction
at most 2/(q+1) < 1/5.

The equal-exponent case still uses the inner
bound. Combining the estimates excludes
a cover by five cubics for every even
q≥8 with the stated inner and field actions.

## The collision argument in odd characteristic

For q = p^f with p odd, replace the parameters
2^e_i by p^e_i. The factors still satisfy
T_i(t)T_i(s) = T_i(t+s), but their inverses
are T_i(-t). If products agree at t and s,
rearrangement yields

    T_1(t-s) = T_2(s) T_3(s-t) T_2(-t).

Cyclically moving the last factor to the
front and taking traces gives

    2 = 2 + (s-t)^(p^e_2 + p^e_3) tr(N_2 N_3).

For distinct inputs this forces the second
and third kernel lines to coincide. Apply
the same argument to the reversed inverse
products, whose nilpotent matrices are the
negatives of the original ones, to get
coincidence of the first and second lines.
The count of exceptional cosets is still
at most a 1/(q+1) fraction.

When the field exponents are unequal, on a
coset with a collision the resulting
linearized polynomial is nonconstant since
some exponent occurs exactly once. Shift
the exponents to leave the last unused
cyclic gap before exponent zero. Every
exponent is at most f-1, so at most q/p
inputs on any exceptional coset can pass
the equation. Consequently the fiber
fraction in SL₂(F_q) is at most

    (q + q/p) / (q(q+1)) = (1 + 1/p)/(q+1).

Inner and field automorphisms descend to the
projective quotient. A test there lifts to
the union of the two opposite target fibers
in SL₂, so its fraction is at most
2(1 + 1/p)/(q+1). For odd q ≥ 13 this
is less than 1/5. For equal field exponents,
use the inner bound instead, doubled as
a fraction for the projective quotient.
The resulting bound is
2 max(4q, q²+q+2)/(q(q²-1)), also below
1/5 for q ≥ 13. Thus five tests cannot
cover these PSL₂ sections under the stated
actions. This leaves small odd fields where
doubling the SL₂ bound is too coarse.

## Exact projective counts for q = 9 and q = 11

Allow conjugation by PGL₂ as well as field
Frobenius. The exhaustive certificate below
finds maximum fibers of size 81 in PSL₂(F9)
and 111 in PSL₂(F11). The latter group has
660 elements, so five fibers cannot cover.
In the former group, all 81-point fibers are
translates of the cube-one set, and every
other fiber has at most nine points. Four
large fibers plus nine points cover at most
333 of the 360 elements, so a five-test cover
would need five distinct large fibers.

Any two distinct large translates in PSL₂(F9)
intersect in at least 16 points. If five covered
the group, their 405 total incidences would
give 45 excess incidences above one per point.
A point of multiplicity m contributes
m(m-1)/2 ≤ (5/2)(m-1) pair incidences. Thus
there would be at most (5/2)·45 pair incidences,
whereas the ten translate pairs contribute at
least 160. This contradiction rules out five
tests also in PSL₂(F9).

The certificate takes q as its command-line
argument. For q=9 it encodes F9 by a basis
with a square root of -1. It enumerates the
first action up to simultaneous conjugation
by PGL₂ and leaves the second action
unrestricted. Simultaneous conjugation sends
fibers and cube-one translates to fibers and
cube-one translates. The two counts therefore
apply to all action pairs in the stated family.

```python
from collections import Counter
from itertools import product
from sys import argv

q = int(argv[1])
def add(a,b):
    if q != 9:
        return (a+b)%q
    return (a+b)%3 + 3*((a//3+b//3)%3)
def mul(a,b):
    if q != 9:
        return a*b%q
    x,y=divmod(a,3)
    z,w=divmod(b,3)
    return (y*w-x*z)%3+3*((x*w+y*z)%3)

plus=[[add(a,b) for b in range(q)] for a in range(q)]
times=[[mul(a,b) for b in range(q)] for a in range(q)]
neg=[row.index(0) for row in plus]
inv=[0]+[row.index(1) for row in times[1:]]
F=list(range(q)) if q!=9 else [times[times[a][a]][a] for a in range(q)]

def normalize(a):
    s=inv[next(x for x in a if x)]
    return tuple(times[s][x] for x in a)
def det(a):
    w,x,y,z=a
    return plus[times[w][z]][neg[times[x][y]]]
def mm(a,b):
    w,x,y,z=a
    r,s,t,u=b
    return normalize((plus[times[w][r]][times[x][t]], plus[times[w][s]][times[x][u]],
                      plus[times[y][r]][times[z][t]], plus[times[y][s]][times[z][u]]))
def mi(a):
    w,x,y,z=a
    return normalize((z,neg[x],neg[y],w))

P=[a for a in product(range(q),repeat=4) if det(a) and normalize(a)==a]
sq={times[a][a] for a in range(1,q)}
G=[a for a in P if det(a) in sq]
ix={a:i for i,a in enumerate(G)}
one=ix[(1,0,0,1)]
M=[[ix[mm(a,b)] for b in G] for a in G]
cube=[i for i in range(len(G)) if M[M[i][i]][i]==one]
masks=[sum(1<<M[a][x] for x in cube) for a in range(len(G))]
intersections=Counter((masks[one]&mask).bit_count() for a,mask in enumerate(masks) if a!=one)
print(q,len(G),len(cube), sorted(intersections.items()), flush=True)
patterns=[(a,e) for a in P for e in range(2 if q==9 else 1)]
def frob(a,e):
    return tuple(F[x] for x in a) if e else a
A={(a,e):[ix[mm(mm(a,frob(x,e)),mi(a))] for x in G] for a,e in patterns}
remaining=set(patterns)
representatives=[]
while remaining:
    a,e=min(remaining)
    representatives.append((a,e))
    remaining.difference_update((mm(mm(b,a),frob(mi(b),e)),e) for b in P)
print('reps',len(representatives),flush=True)
sizes=set()
translate_set = set(masks)
for key in representatives:
    alpha=A[key]
    first=[M[x][alpha[x]] for x in range(len(G))]
    for beta in A.values():
        hits=Counter(M[first[x]][beta[x]] for x in range(len(G)))
        sizes.update(hits.values())
        for target in (t for t, n in hits.items() if n > 11):
            assert sum(1 << x for x in range(len(G))
                       if M[first[x]][beta[x]] == target) in translate_set
assert max(sizes) == len(cube)
assert max(n for n in sizes if n < len(cube)) == (11 if q == 11 else 9)
if q == 9:
    assert min(intersections) == 16
```

## Diagonal actions in the uniform projective bound

For conjugation by a,c in GL₂(F_q), the equal-field
case still reduces to y² h y = k. Now y ranges
over matrices of a fixed nonzero determinant
rather than determinant one, and h may have
arbitrary nonzero determinant. Choose scalars
λ,μ in F_(q²) with λ² det(y) = μ² det(h) = 1.
Set Y = λy, H = μh, K = λ³μk. Then
Y² H Y = K and Y,H have determinant one.

The earlier trace calculation bounds the number
of nonsingular cases by 2q, even over F_(q²):
tr(Y) takes values in λ F_q, while
u = tr(Y)tr(YH) takes values in μ F_q since
λ² is in F_q. There are only q possible u,
and the same quadratic argument applies to
each nonzero u. For singular uI-H, the
consistency argument still fixes tr(Y).
Dividing uI-H by μ gives a rank-one matrix
over F_q. Dividing the right side of the
matrix equation by λμ gives a matrix over F_q,
since λ² and μ² are in F_q. Thus after scaling
back the rank-one equation for y and its trace
cut down to at most q possibilities over F_q,
just as before. This gives 4q for nonscalar h.

If h is scalar, the cube-root count can be
done directly over F_q with y of fixed
determinant δ. For a nonscalar target its
centralizer is still two-dimensional. For
a scalar target, the formula
y³ = (tr(y)²-δ)y-δ tr(y)I
fixes the trace of every nonscalar root.
The determinant count for one trace again
gives at most q²+q possibilities, plus at
most two scalar roots. Thus the same uniform
bound holds with diagonal conjugations.
The unequal-field unipotent proof also
allows them, because it only uses invertible
conjugating matrices and transitivity of
SL₂ on lines. Therefore the projective
exclusion for odd q≥13 applies to inner,
diagonal and field actions together.

For q=7, the small-field certificate above
with argument 7 independently gives fibers
of at most nine points except for translates
of the 57-point cube-one set. The anchored
search used for GL₃(F2) gives the same
four-translate maximum of 156 and excludes
a cover by five translates. To reproduce it,
use the q=7 certificate's `masks[one]` as
the anchor and `set(masks)` as the translate
family in that search. Thus the exclusion
covers every odd prime power q≥7 with the
stated actions, using the small certificates
at q=7,9,11.

## Bounded projective rank-one factors in a covered product

For the rank-one families above, the single-factor
fiber fractions have a common bound 7/20. This
includes A5, the even groups with q≥8, and the
odd projective groups with q≥7. For groups
parametrized by q the same estimates also give
the weaker numerical bound 4/q, which is useful
because it tends to zero. Assign parameter 4
to the separately enumerated A5.

Suppose a normal section is a product of these
factors, with coefficient actions permuting
isomorphic factors and using the stated actions
on each factor. On one chosen output coordinate
of parameter q, a cubic test either uses the
same input coordinate three times or has an
input coordinate occurring exactly once. In
the first case use the single-factor fiber
bound; in the second case the condition has
fraction exactly 1 over the order of the
factor, by conditioning on the other inputs.
Both bounds are at most 4/q and at most 7/20.
As in the A5 argument, all these estimates can
be made on finite samples of input coordinates.

For r surviving cubic tests, a cover therefore
requires q ≤ 4r on every factor. Also, from any
k chosen output coordinates of each equation,
at least ceil(k/7) have disjoint input sets.
Using independence on those inputs gives the
additional necessary condition

    r (7/20)^ceil(k/7) ≥ 1.

So the number of factors is at most
7 floor(log_(20/7)(r)). These bounds apply
also to a restricted direct sum. They exclude
any finite cubic cover of an infinite product
section of the stated form.

In particular, suppose G is separated by
quotients that are products of these factors,
and G admits a cover by r ordinary cubic
equations. The cover projects to each quotient,
so every factor has order at most (4r)³,
by the rank-one order formula and the bound
on q. Each quotient therefore satisfies
x^(((4r)³)!) = 1. Separation implies this
same identity in G. The degree bound on the
projected cover gives a common exponent even
when the separating family itself is infinite.

## Residual reduction with solvable radicals of bounded derived length

Suppose G is separated by finite quotients F whose
solvable radicals R_F have derived length at most l.
Suppose also that each F/R_F is a product of the
rank-one factors above. Projecting the r cubic
equations to F/R_F bounds the order of every
factor by (4r)³, so each quotient of a radical
has exponent dividing E = ((4r)³)!.

This need not give a common exponent for the
radicals. Instead normalize the original cubic
words to P_i(x) = b_i, and use the uniform
polynomial Q from the solvable orbit argument:
compose all the maps x ↦ P_i(x^(r!)) in one
fixed order. In each finite quotient F the
images of these same maps preserve every normal
subgroup. For any normal U, restricting the
cover to U and passing to U/U′ gives a cover
by homomorphism fibers. At least one kernel
has index at most r, so its corresponding map
takes U into U′. All other maps preserve U′,
and hence Q takes U into U′. In particular
the same word works for every derived term
of every R_F, without choosing an equation
depending on F.

Thus Q iterated l times on x^E is trivial
in every F. Separation gives this one positive
identity on G. The degree is
E · (3r!)^(rl). The argument also allows
unbounded overall radical derived length if,
inside each radical, the subgroups generated
by the coefficient-conjugation orbits of the
values of x^E have uniformly bounded derived
length. For this variant take U to be that
invariant orbit subgroup and use its derived
series in place of the radical's. The cover
still projects on U/U′, and the same Q works.

## Coprime Sylow factors and the coefficient action

Let P be a finite normal p-subgroup with p≠3.
For one cubic restricted to P write its left
side as P_i(x) = x α_i(x) β_i(x), with both
automorphisms induced by the coefficients.
Choose a characteristic central series of P
with elementary abelian factors, such as the
lower exponent-p central series. On a layer V
the effect of replacing x by xz, for z in that
layer's subgroup, is addition of

    (I + α_i + β_i)(z mod the next subgroup)

to the output difference in V. This is because
the layer is central in the relevant quotient.

If these linear maps have trivial kernels on
every layer, P_i is injective. For two inputs
with the same value, start with their ratio
in P. The layer calculation moves the ratio
into the next subgroup, and induction gives
equality of the inputs. More generally the
size of any fiber is at most the product of
the kernel sizes across the layers: each
allowed input coset at one layer has at most
the indicated number of lifts that satisfy
the next condition.

A sufficient hypothesis for injectivity is
that the subgroup generated by α_i and β_i
in Aut(P) is a p-group. Its action on each V
then admits an invariant flag with trivial
one-dimensional factors. To construct the
flag, a p-group acting on a nonzero finite
F_p-space has a nonzero fixed vector by
counting orbits modulo p. Iterate the argument
on the quotient by that vector. In a basis
for this flag, I+α_i+β_i is triangular with
diagonal entries 3, hence invertible.
This hypothesis can be checked separately
for each equation and each Sylow factor.

Consequently, if every cubic in an r-equation
cover meets this hypothesis on a given normal
p-subgroup with p≠3, then |P|≤r. In the
residual argument this gives a uniform common
exponent for all the controlled Sylow factors
of the nilpotent radicals, with no bound on
their initially allowed nilpotency classes.

The action condition matters even on an
abelian layer. For instance, on the additive
group of F7, multiplication by 2 and by 4
are allowable actions of order three and
I+α+β = 0. They are induced by conjugation
in the corresponding semidirect product, and
the normalized cubic has a full fiber on
the normal F7 subgroup. Thus coprimality
with the degree alone does not ensure
injectivity on the radical.

## Restricting the primes in a nilpotent radical

Let F be a finite quotient as in the residual
rank-one argument, now with nilpotent radical R
and |F/R|≤M. Each Sylow factor P of R is normal
in F. On the characteristic elementary abelian
central layers of P, conjugation by R acts
trivially: P acts trivially by centrality, and
the other Sylow factors commute with P. Thus all
coefficient actions on these layers factor
through F/R.

For a cubic let a,b be its two coefficient
actions in F/R, using the convention in which
the induced action on the layer is a left
representation. Work in the subgroup H
generated by a,b. In the integral group ring
of H, let L be the matrix of left multiplication
by 1+a+b in the group basis. Every column has
Euclidean norm at most three. Hence if det(L)
is nonzero, its absolute value is at most 3^M
by the determinant bound by column norms.
For p>3^M the matrix is therefore invertible
modulo p. Surjectivity of left multiplication
gives a right inverse of 1+a+b in F_p[H],
which is also a left inverse by finite
dimension. So I+α+β acts invertibly on every
layer of the Sylow p-factor, regardless of
the dimensions of the layers.

A sufficient condition for det(L) to be
nonzero is that H be an ℓ-group for any
prime ℓ≠3. In the regular representation
over F_ℓ, a flag with trivial factors makes
L triangular with diagonal entries 3.
It is therefore invertible modulo ℓ and
its integer determinant is nonzero.
The prime ℓ can vary with the equation
and with the finite quotient.

If every cubic has nonzero determinant
in this test, then on every Sylow factor
with p>3^M each of the r cubic fibers has
at most one point. Such a factor has size
at most r, so no prime greater than
max(r,3^M) divides |R|. The rank-one product
bound provides one value of M for all
finite quotients in the separating family.
This controls the set of primes uniformly,
even when the nilpotency classes vary.
It leaves the exponents and orbit derived
lengths at the finitely many remaining
primes to be controlled separately.

## Dense order-three norms bound the derived length

Let P be a finite p-group with p≠3 and let α be
an automorphism of order three. For the cubic norm
N_α(x) = x α(x) α²(x), the linear map on each
elementary abelian central layer V is
I+α+α². Dividing by 3 gives projection onto
C_V(α), since it acts as the identity on fixed
vectors and its image consists of fixed vectors.
Thus the fraction of P in any fiber is at most
the reciprocal of the product of |C_V(α)|
over the layers, by the layer fiber count.

That product equals |C_P(α)|. To see the
surjectivity on fixed points in a quotient
U/W of the series, form U semidirect the
cyclic group of order three, with generator
a acting as α. If xW is fixed, then the
conjugate of a by x belongs to W⟨a⟩.
Its subgroup and ⟨a⟩ are Sylow 3-subgroups
there and are conjugate by an element of W.
Both generators have the same image in
W⟨a⟩/W, so adjusting x by an element of W
gives a representative that centralizes a.
The kernel of the map on fixed points is
C_W(α). Multiplication down the series
proves the product formula.

In particular, a norm fiber of density at
least 1/r forces |C_P(α)|≤r. Khukhro's
prime-order automorphism theorem for finite
nilpotent groups gives a subgroup of bounded
index and bounded nilpotency class in P, with
bounds depending only on 3 and r. Passing to
its core bounds the index by the factorial of
the original index and preserves the class
bound. The quotient by the core is a p-group
of bounded order, so the derived length of P
is bounded in terms of r alone. [Khukhro, introduction and references 10–11](https://eprints.maths.manchester.ac.uk/1893/1/eart072.pdf)

This applies to a covered nilpotent radical
when on every Sylow factor P of prime
p≠3 each of the r cubic maps is either
injective or an order-three norm. Some fiber
on P has density at least 1/r. An injective
one yields |P|≤r; a norm gives the derived
length bound just proved. The direct product
of the prime-to-three factors has the same
uniform derived length bound, irrespective
of how many such factors occur. Together
with any separate uniform bound on the
3-factor, the residual rank-one construction
then gives one positive identity upstairs.

## The modular norm rank and a bound on dense targets

On a characteristic elementary abelian layer
of a finite 3-group, the norm operator for an
order-three action is (α-I)². Its rank counts
the Jordan blocks of size three. The fiber
product bound therefore limits the total number
of those blocks to floor(log_3 r) for a fiber
of density at least 1/r. This constraint alone
cannot bound derived length. Take any finite
3-group H and put P = H × C3², with α trivial
on H and a nontrivial transvection on C3².
Then α has order three, but (α-I)² is zero
on every layer of the lower exponent-3
central series. The derived length of H can
be arbitrarily large, for instance in upper
unitriangular groups over F3 as the matrix
dimension grows. This example concerns the
layer ranks alone and asserts no dense fiber.

One can instead control the targets of dense
shifted cube fibers by using the exact cube
equation. Let P be finite and normal in an
ambient group, and suppose (xa)³ = b for a
fraction at least δ of x in P. For the norm
of an order-three action one can use the
semidirect product with a of order three.
Every root in the coset Pa centralizes b.
Hence the roots lie in a coset of C_P(b).
Put B = ⟨b⟩ ∩ P. Right multiplication by B
preserves that centralizer coset, and changes
the cube by multiplication by the cube of
the B-element. Each B-orbit therefore has
at most |B[3]| points in the target fiber.
It follows that

    [P:C_P(b)] · |B³| ≤ 1/δ.

In particular, for targets b in P, both their
orders and the sizes of their P-conjugacy
classes are bounded in terms of δ. For at
most r such dense targets, their normal
closure N in P has bounded order in terms
of r and δ. It is generated by a bounded
number of bounded-order conjugates, each
with a bounded conjugacy class. Intersecting
their centralizers shows that Z(N) has
bounded index in N. The quantitative form
of Schur's theorem bounds |N′|, and N/N′
is abelian on a bounded number of generators
of bounded order. [Schur's theorem and Wiegold's bound](https://doi.org/10.1016/j.jalgebra.2018.02.023)

For a cover of P by r shifted cubics with
targets in P, retain the fibers of density
at least 1/(2r). Their union has density at
least 1/2, by the union bound on the omitted
fibers. Quotient by the bounded normal closure
of the retained targets. If the shifts act
on P through one common outer action of order
dividing three, take the normal closure also
under that action by adjoining its at most
three translates of every target. The same
bounds on orders and P-conjugacy classes
apply. The retained equations become
cube-one tests in the quotient and their
union still has density at least 1/2, since
quotient fibers have equal sizes. This
reduction uses actual coverage to control
targets where the layer ranks alone do not.

## Exact density for a norm that permutes 3-group factors

Let P be a finite direct product of 3-groups and
let α be an action of order dividing three that
permutes its direct factors. The norm equations
separate across the orbits of that permutation.
On a three-cycle with isomorphic factors H,
choose identifications along α so that the action
is a pure cycle. This is possible because the
composition around the cycle is α³ = 1.
For the cube-one equation, the three output
conditions then reduce to xyz = 1 in H. The
other two outputs are cyclic rotations of
that product. Thus this orbit contributes
exactly 1/|H| to the density. For an arbitrary
fixed target, one output still fixes z uniquely
given x and y, so the density contribution is
at most 1/|H|. All these conditions on disjoint
orbits are independent.

Consequently any norm fiber of density δ
forces the product of |H| over the moving
orbits to be at most 1/δ. In particular the
whole moving subproduct has order at most
δ^(-3). This excludes a dense norm in a cyclic
wreath section with a base factor of unbounded
order, even in characteristic three where
small ranks on central layers are inconclusive.

If α is the identity on the fixed factors,
a fixed factor with exponent greater than
three contributes at most 7/9. For the
identity target this is Laffey's bound for
finite 3-groups. For a nonidentity target b,
inversion pairs its fiber with the equally
large disjoint fiber at b^(-1), so the bound
there is at most 1/2. [Laffey, The number of solutions of x³ = 1 in a 3-group](https://doi.org/10.1007/BF01301629)

Thus if at least one of r covering cubic
norms has these permutation actions and has
density at least 1/r, for that norm the moving
subproduct has order at most r³, and at most
floor(log_(9/7) r) fixed factors have exponent
greater than three. In particular this
conclusion applies when all r tests have
these actions, since a cover supplies a
fiber of density at least 1/r. Nontrivial
order-three actions on fixed factors are
outside the fixed-factor estimate.

## What a dense norm controls on an abelian 3-group

Let A be a finite abelian 3-group, written additively,
and let α³ = I. Every nonempty fiber of
N = I+α+α² has density 1/|N(A)|. If a fiber has
density at least 1/r, set t = floor(log_3 r).
Then 3^t kills N(A). Two immediate consequences
are bounds of 3^(t+1) on the exponents of both
the fixed group A^α and the quotient A/(α-I)A.
Indeed N is multiplication by 3 on fixed points
and on the quotient where α becomes trivial.

More precisely, B = 3^t A has N(B) = 0. On B,
the identity (α-I)² = N - 3α becomes
(α-I)² = -3α. In particular (α-I)² B = 3B.
Thus the large powers are governed by a pure
cyclotomic action. If α fixes 3^k A pointwise,
then 3^(k+1)A lies in N(A), which bounds the
exponent of A by 3^(k+t+1).

There is no exponent bound from density alone.
For A = (Z/3^n Z)² take α given on column vectors
by the matrix with rows (0,-1) and (1,-1).
It has order three and N is the zero map over
the integers, hence also modulo 3^n. Its
cube-one norm fiber is all of A although the
exponents of A grow with n. The same example
gives an entire cube-one coset in the
semidirect product A ⋊ ⟨α⟩. Any general
bound for dense modular norms must therefore
allow unbounded exponent even for the abelian
part. A bound on derived length or a positive
identity with coefficients remains possible.

## Dense class-two cubic fibers bound all values

Let P be a finite 3-group of class at most two.
Use the associated additive group L, with addition
x+y = xy[x,y]^(-1/2), where halving is well-defined
on the odd-order central commutator subgroup.
In these coordinates the group product is addition
plus half the commutator, the bracket is additive
in each variable, and automorphisms are additive.
In particular x α(x) β(x) on P is the polynomial

    F(x) = A(x) + Q(x),
    A(x) = x + α(x) + β(x),
    Q(x) = ([x,α(x)] + [x,β(x)] + [α(x),β(x)])/2.

This works for any two automorphisms. The polar
form B(x,h) = Q(x+h)-Q(x)-Q(h) is bilinear and
B(x,x) = 2Q(x).

Suppose S is a fiber of F of density at least 1/r.
For uniformly independent x,h, the event that
both x and x+h lie in S has probability at least
1/r². For fixed h it requires
B(x,h) = -A(h)-Q(h). The fraction satisfying this
linear equation is at most 1/|B(L,h)|.
Put M = 2r². If |B(L,h)|>M the fraction is at
most 1/M, so the set of h with |B(L,h)|≤M has
density at least 1/M.

Let e be the largest power of three at most M,
and let J be the additive subgroup generated by
these h. Since [L:J]≤M and is a power of three,
eL is contained in J. For each of the generating
h, the image B(L,h) has exponent dividing e.
Bilinearity extends that bound to B(L,J). Thus
e² kills B(L,L), and since doubling is invertible
it also kills Q(x) for all x.

Pass to the additive quotient by the subgroup
D generated by all Q(x). On S the linear map A
modulo D is constant. Its image has order at
most r because its fiber containing S has density
at least 1/r. Let d be the largest power of
three at most r. Then dA(x) belongs to D for every
x, so e²d kills all A(x) as well as all F(x).
Group powers agree with additive multiples on
each individual element of P. Therefore

    (x α(x) β(x))^(e²d) = 1

throughout P. In contrast to the modular layer
rank bound, this uses density in the exact fiber
and controls the entire image of the cubic.

## Dense cubic values over a bounded-exponent central quotient

Let P be finite, let F(x) = x α(x) β(x) with
automorphisms α and β, and suppose a fiber has
density at least 1/r. Write Z = Z(P). For
z in Z,

    F(xz) = F(x) · z α(z) β(z).

The restriction F|Z is a homomorphism, and
in each coset of Z the fraction passing the
original test is zero or 1/|F(Z)|. Averaging
gives |F(Z)|≤r.

If P/Z has exponent dividing m, consider
H_x = ⟨x, α(x), β(x)⟩ for each x. Its quotient
by H_x ∩ Z is three-generated with exponent
dividing m, so its order is bounded in terms
of m by the restricted Burnside theorem.
In particular the center index of H_x
is bounded. Schur's theorem now bounds
|H_x′| uniformly in terms of m.
[Restricted Burnside bounds](https://doi.org/10.1112/S0024609302001479)
[Schur's theorem and Wiegold's bound](https://doi.org/10.1016/j.jalgebra.2018.02.023)

In H_x/H_x′ we have F(x)^m = F(x^m), and
x^m belongs to Z. Thus F(x)^(m r!) belongs
to H_x′, since F(x^m) has order dividing r!.
A factorial of the uniform Schur bound
annihilates the remaining value. This bounds
the orders of all F(x) in terms of m and r,
even if P has unbounded exponent and
unbounded nilpotency class.

For nilpotent P of bounded class c, the
same conclusion has an elementary bound:
each layer γ_j(P)/γ_(j+1)(P) for j≥2 has
exponent dividing m. Its simple commutator
generators are multilinear modulo the next
layer, and taking the first argument to its
m-th power makes it central. Hence P′ has
exponent dividing m^(c-1), and F(x) has
order dividing m^c r!. This handles the
class-three case with bounded P/Z exponent
without needing an additive coordinate
formula with denominators divisible by 3.

There is a different direct extension for a
class-three 3-group when γ₃(P) has bounded
exponent s. Project the dense fiber to the
class-two quotient by γ₃(P), where its density
can only increase. The class-two result gives
one bound T for the orders of its projected
values, and hence F(x)^(Ts) = 1 in P. These
two extensions leave the case where both the
central quotient and the third commutator
subgroup have unbounded exponent.

## Finite differences handle arbitrary bounded nilpotency class

First let f map a finite group G to an abelian
group, written additively. Define
Δ_h f(g) = f(gh)-f(g), and suppose every
(d+1)-fold difference vanishes. If one fiber
has density at least δ, then all differences
f(g)-f(1) have order bounded by a common
integer depending only on d and δ.

Induct on d, the constant case being immediate.
Write S for the dense fiber. For at least a
fraction δ²/2 of the increments h, the intersection
of S and S h^(-1) has density at least δ²/2:
its average over h is at least δ² and no
individual density exceeds one. For each such
h, Δ_h f has degree at most d-1 and has a
zero fiber of density at least δ²/2. Induction
therefore gives one integer E annihilating the
entire derivative for every such h. In using
induction, a point where the derivative is zero
allows the statement about differences from
its value at 1 to be converted to a bound
on all its values.

The map E f is right-invariant under the
subgroup generated by those increments.
This subgroup has index at most ceil(2/δ²).
Let L = ceil(2/δ²)!. For any g its L-th
power is in that subgroup, by the coset
action. So the sequence n ↦ E f(g^n)
has period L and has vanishing (d+1)-st
ordinary difference. If Δ is its forward
difference, periodicity gives

    0 = LΔ + binom(L,2)Δ² + … + binom(L,d)Δ^d

as an identity on that sequence. Applying
successive differences, starting with
Δ^(d-1), shows that L kills its d-th
difference, L² kills its (d-1)-st
difference, and L^d kills its first
difference. Thus E L^d kills f(g)-f(1),
as required.

For a finite nilpotent target P of class
c, let F be any pointwise product of
homomorphisms into P. Leibman's lower
central degree bound gives degree at most
c for F and all its pointwise powers:
homomorphisms have lower central degree
at most (1,2,…,c), and maps with that
bound are closed under products.
[Leibman, Polynomial mappings of groups, Proposition 3.4](https://people.math.osu.edu/leibman.1/papers/pon.pdf)

If F has a fiber of density at least δ,
project to P/γ_c(P). The projected fiber
has at least the same density. By induction
on c there is a uniform exponent T for
the projected values. Thus F^T takes
values in the abelian group γ_c(P), has
degree at most c there, and still has a
fiber of density at least δ. Since F(1)=1,
the abelian difference argument bounds
all its values. This proves a common
bound depending only on c and δ for the
orders of all values of F. It handles
class three even when both the third
commutator subgroup and the quotient by
the center have unbounded exponent.

## Extending the residual reduction beyond rank-one products

Normalize an ordinary cubic to an automorphic word
for x³. A cover by r cubics supplies an automorphic
fiber of density at least 1/r in each finite
quotient F. Bors's automorphic fiber theorem bounds
the alternating degrees and classical Lie ranks
of the nonabelian composition factors in terms
of r. This bound applies with arbitrary
intervening coefficients, since the normalized
factors are conjugates of the input.
[Bors, Fibers of automorphic word maps, Theorem 1.2.2](https://arxiv.org/abs/1608.00131)

Suppose in addition the finite quotients under
consideration have all their nonabelian
composition factors in a fixed finite list.
This holds, for example, if their Lie-type
field sizes are bounded: combine that with
the rank and degree bounds and the finite
exceptional and sporadic lists. Let R be the
solvable radical of F and S the socle of F/R.
The latter is a product of nonabelian simple
groups. The projected cover of F/R restricts
to S, and its coefficient actions permute
isomorphic factors and apply automorphisms
of the factors.

For an output coordinate, if the three input
coordinates are not all identical, one
occurs exactly once and conditioning on the
other two bounds the fraction by the
reciprocal of the factor's order. Otherwise
the test is an automorphic cubic on one
simple group. Such a map is nonconstant:
the length-three case of Bors's very strongly
multiplicity-bounding result excludes
constant varied coset maps, which include
these maps up to multiplication by a fixed
element. Since the factor list is finite,
there is one constant θ<1 bounding the
fraction passing any output condition.
[Bors, Fibers of word maps and the multiplicities of nonabelian composition factors, Lemma 6.5](https://arxiv.org/abs/1703.00408)

Use the disjoint coordinate count from the
rank-one argument. If S has k factors, a
cover requires r θ^ceil(k/7) ≥ 1. This
bounds the order of S. Moreover its
centralizer in F/R is trivial: any nontrivial
normal subgroup of F/R contains a minimal
normal subgroup, which is already in S,
while S itself has trivial center. Thus
F/R embeds in Aut(S), giving a uniform
bound on the radical index even when
F/R itself is not a direct product.

If a separating family of these quotients
also has uniformly bounded radical derived
length, the residual construction applies.
Use the factorial of the uniform radical
index bound in place of the earlier
rank-one exponent, followed by the same
uniform polynomial Q down the radicals.
This extends the residual result to
arbitrary bounded-field families. The
argument still needs control of field sizes
at bounded Lie rank and of derived length
inside the radicals.

## Transvection collisions in higher linear and symplectic rank

Let P = SL_n(F_q), n≥2, and allow inner, diagonal,
field and inverse-transpose actions. On a coset of
U(t) = I+tE₁₂ each of the three variable images
again contributes a factor T_i(t) = I+t^(p^e_i)N_i,
where q=p^f and N_i has rank one and square zero.
Move the constant matrices M_i, the images of the
coset representative, to the left as before.
Equality at two distinct inputs gives the same
trace calculation, with 2 replaced by n:
tr(N₂ N₃) must vanish. This follows by cycling
one factor past the trace and using T_i(s)T_i(t)
= T_i(s+t). The coefficient multiplying
tr(N₂ N₃) is nonzero for distinct parameters.

Before moving the constants write the corresponding
nilpotents as N′₂,N′₃. The necessary condition is
now tr(M₃^(-1) N′₂ M₃ N′₃) = 0. Write a rank-one
matrix as a column times a row. The trace of the
product vanishes exactly when the image line of
one matrix lies in the kernel hyperplane of the
other, in at least one of the two directions.
For uniform coset representative g in P, M₃
is uniform in P. Both its action on lines and its
action on hyperplanes are transitive. Thus each
incidence has probability (q^(n-1)-1)/(q^n-1)
< 1/q. Their union has probability less than
2/q. The trace condition is unchanged when g
is replaced by g U(t), since the extra third
matrix commutes with N′₃. Therefore fewer than
2/q of the U-cosets can have a collision.

On the other cosets at most one input per
target passes the cubic test. The total fiber
fraction is less than 3/q. A target in PSL_n
has at most n central lifts to SL_n, so its
fraction is less than 3n/q. In particular an
r-equation cubic cover of a projective linear
section with these actions requires q < 3nr.
Together with the bounded-rank reduction,
this bounds the field sizes for the linear
family of simple sections.

For Sp_(2n)(F_q) the same reasoning works
with a symplectic transvection and actions
given by symplectic similitudes and field
automorphisms. A rank-one symplectic nilpotent
has the form v ↦ c⟨u,v⟩u for the alternating
form. The product trace vanishes exactly
when the two image lines are orthogonal,
so the exceptional fraction is now less
than 1/q by transitivity on lines. The
cubic fiber fraction is less than 2/q,
and less than 4/q in the projective quotient
whose center in the covering matrix group
has size at most two. This bounds the
fields for the symplectic sections with
the specified actions as well.

## Unitary and odd-characteristic orthogonal incidences

For SU_n(q), n≥3, take an isotropic line and
its unipotent subgroup of rank-one transvections
parametrized by F_q. The matrices have the form
I+tN with N(v) proportional to ⟨u,v⟩u for a
vector u on that line, using a Hermitian form
linear in v. The nonzero scalar in N has field
trace zero. Unitary similitudes and field actions
preserve this family, allowing a Frobenius
power and a fixed scalar on the parameter.
The product trace of two such nilpotents
vanishes exactly when their isotropic lines
are orthogonal, since the two cross pairings
are conjugates up to nonzero scalars.

The special unitary group acts transitively
on isotropic lines. Witt extension gives an
isometry sending one line to another, and
its determinant can be corrected by a
unit-norm scaling on a nonsingular line in
the complement of a hyperbolic plane through
the target line. For fixed isotropic u,
write a vector as a u+b w+z in that
hyperbolic decomposition. If b≠0, each b
and z admits exactly q values of a making
the vector isotropic, by the field trace
equation. There are (q²-1)q^(2n-3) such
nonorthogonal vectors. If b=0 there are
at most q^(2n-2) vectors. Thus the
probability of orthogonality for a uniform
isotropic line is at most q/(q²-1) < 2/q.
The same trace collision count therefore
bounds the SU_n fiber fraction by 3/q.
Lifting a projective target adds at most
n central choices, giving a bound 3n/q.

For an odd-characteristic orthogonal space
of dimension n≥5 and Witt index at least
two, use a totally singular plane U with
basis u,v. The operator

    N(x) = B(v,x)u - B(u,x)v

has rank two and square zero. Its
one-parameter isometries I+tN belong to Ω:
they have odd prime-power order and
Ω has index two in SO.
[Orthogonal matrix groups and the spinor norm](https://docs.gap-system.org/doc/ref/chap50_mj.html)

For two such nilpotents on planes U and W,
the product trace is, up to a nonzero
scalar and sign, twice the determinant of
the pairing matrix between their bases.
In odd characteristic, its vanishing is
equivalent to W containing a line in U^⊥.
For uniform conjugation by SO, each of the
q+1 lines of W is a uniform singular line.
Indeed Witt extension gives transitivity,
and a reflection in a nonsingular vector
orthogonal to the target line corrects the
determinant if necessary.

To count singular lines in U^⊥, choose
dual hyperbolic coordinates (a,b,z) with
a,b in F_q² and z in a nondegenerate
n-4 dimensional complement. Singularity
is given by a·b + Q(z) = 0 after choosing
the normalization of the quadratic form.
There are (q²-1)q^(n-3) singular vectors
with b≠0. With b=0, the condition Q(z)=0
has at most 2q^(n-5) solutions, by solving
in a diagonal coordinate with nonzero
coefficient. The resulting number of
vectors is at most 2q^(n-3). Thus any
one of the lines lies in U^⊥ with
probability at most 2/(q²-1). The union
bound gives 2/(q-1) over SO, and at most
4/(q-1) over the index-two subgroup Ω.

The coset collision argument now gives
a fiber bound 1/q + 4/(q-1) in Ω, and
at most twice this in the projective
matrix quotient. The argument applies
to coefficient actions induced by
semilinear similitudes, which preserve
these rank-two one-parameter subgroups.
It leaves even characteristic, where
the factor of two in the trace vanishes,
and actions outside that matrix family
such as triality.

## A rank collision test in even-characteristic orthogonal groups

The orthogonal trace comparison can be replaced
by a rank comparison, which works in both
characteristics. On a unipotent coset, write
the three factors as T_i(t) = I+f_i(t)N_i,
where each f_i is a bijective additive map
of the parameter field and N_i has rank two
and square zero. Equality of the products at
t ≠ s gives

    T_1(t-s) = T_2(s) T_3(s-t) T_2(-t).

The right side is conjugate to
T_3(s-t)T_2(s-t), by cycling T_2(s)
past the other factors. Its difference
from the identity must therefore have
rank two, the rank on the left side.

Suppose the image planes U and W of N₂
and N₃ have a nondegenerate pairing.
Each is totally singular, so they are
disjoint and the restrictions N₂|W
and N₃|U are invertible maps to U and W
respectively. On U⊕W the two unipotents
are opposite block shears, with nonzero
scalar parameters. Their product minus
the identity is invertible there. Indeed
if their upper and lower blocks are A
and B, the product in lower-then-upper
order minus the identity sends (u,w)
to (Aw, Bu+BAw). Vanishing forces w=0
and then u=0. Its rank is at least four,
a contradiction. Thus collisions again
force degeneracy of the plane pairing.

For a nonsingular quadratic space of even
dimension at least six in characteristic
two, use the same operator
N(x) = B(v,x)u-B(u,x)v on a totally
singular plane ⟨u,v⟩. The transformations
I+tN preserve the quadratic form, since
Q(Nx)=0 and B(x,Nx)=0. They belong to Ω:
their rank difference from identity is
even, so their Dickson invariant is zero.
[The Dickson invariant as rank parity](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/blms.12748)
[The corresponding finite orthogonal matrix group](https://magma.maths.usyd.edu.au/magma/handbook/text/805)

The plane count above works in this
characteristic too. In its b=0 step, the
remaining nonsingular quadratic form is
a nonzero degree-two polynomial, with at
most 2q^(n-5) zeros by the polynomial
root bound in several variables. The full
isometry group is transitive on singular
lines by Witt extension, and the
index-two Dickson kernel increases the
bound by at most two. Hence the fraction
of possible collision cosets is at most
4/(q-1), and the matrix-group fiber
fraction is at most 1/q+4/(q-1). The bound
works for semilinear similitudes of the
quadratic space. It excludes unbounded
field sizes in this orthogonal family for
a fixed-size cubic cover.

## Split D4 triality via a fixed simple root

For the split projective group of type D4,
lift the inputs and the coefficient actions
to the split spin group Spin8(F_q). The graph
automorphisms act on the pinned Chevalley root
groups by the diagram permutations. In particular
the root group for the central simple root is
preserved by the whole diagram symmetry group.
Inner actions send it to conjugates, diagonal
actions rescale its parameter, and field actions
apply a Frobenius power. Thus for an action
written as an inner action followed by diagonal,
field and graph actions, its restriction to that
one chosen root group is a conjugate of the same
one-parameter root group with a reparametrization.
This covers triality even in odd characteristic,
where it need not act on the natural orthogonal
matrix quotient itself.
[Split D4 graph automorphisms on the simply connected cover](https://www.math.ualberta.ca/~chernous/ChernousovPublications/CEKT2_Feb20_2013.pdf)
[Triality on Chevalley root elements](https://pure-oai.bham.ac.uk/ws/files/39346777/Goodwin_et_al_The_generic_character_table_Communications_in_Algebra_2017.pdf)

After evaluating the actions on Spin8, send
the matrix products to its natural orthogonal
representation, whose image is Ω₈⁺(q).
The chosen root elements have square-zero
rank-two nilpotent parts, with totally
singular image planes, in this representation.
Hence the rank collision argument applies
to the represented products. It does not
require the whole representation to intertwine
the graph action. In particular, the image of
the third action on a uniform coset
representative is uniform in Ω, since the
action is bijective on Spin8 and the
representation is onto Ω. The incidence
count gives the same bound 1/q+4/(q-1)
for the fraction passing any fixed lifted
target. Lifting a projective target permits
at most four central choices on Spin8,
so the projective fraction is at most

    4 (1/q + 4/(q-1)).

Thus a bounded-size cover also bounds q in
the split D4 family with triality. The
argument uses uniform sampling in the split
spin group and does not give the needed
plane incidence estimate inside the twisted
fixed-point group of type ³D4.

## The largest Bruhat cell gives opposite root groups

There is a matrix-independent version of the
collision bound for split Chevalley groups.
Work first on the simply connected finite
group G. Let X = X_θ be the highest-root
subgroup for a split Borel B. The Borel
normalizes X, since its torus scales X
and no positive root can be added to θ
to yield a root. The longest Weyl element
w₀ takes θ to -θ. Consequently if h lies
in B w₀ B, the pair X and X^h is conjugate
to the pair of opposite root subgroups
X_θ and X_(-θ). The split Bruhat cell
sizes are |B| q^length(w). The complement
of the largest cell therefore has fraction
at most (|W|-1)/q.
[Bruhat decomposition and the longest element](https://math.stanford.edu/~conrad/249BW16Page/handouts/bruhat.pdf)

For a cubic test on a coset gX, allow
coefficient actions built from inner,
diagonal, field and pinned diagram actions.
Each sends X to an inner conjugate of X,
with a nonzero rescaling and Frobenius
power on its parameter. Diagram actions
preserve θ because it is the highest root.
As in the matrix argument, move all constant
factors to the left. The relative conjugator
between the second and third resulting root
groups is uniform when g is uniform: up to
fixed factors it is the inverse of the
third action on g. Replacing g by gX
changes this conjugator by left
multiplication by an element of X, so
membership in the largest Bruhat cell
is constant on each input coset.

On an input coset in the largest-cell
case, a collision at t ≠ s gives

    T_1(t-s) = T_2(s) T_3(s-t) T_2(-t).

The right side is conjugate to
T_3(s-t)T_2(s-t). As T_1(t-s) is a
p-element, the product of those two
opposite-root elements must be a p-element.
They are images of the upper and lower
unipotent matrices with parameters
a and b in the rank-one SL₂. Their
product has trace 2+ab and a noncentral
semisimple element of SL₂ cannot become
a p-element upon passing through the
central kernel of the root map. Thus
2+ab must equal 2 or -2. Both parameters
are nonzero for distinct t and s, so
in characteristic two a collision is
impossible. In odd characteristic the
only possibility is ab=-4.

Writing q=p^f, the odd-characteristic
condition has the form
(s-t)^(p^i+p^j) = C for a nonzero constant
C on the chosen coset. The count of
nonzero solutions is bounded by
gcd(q-1, p^i+p^j) ≤ sqrt(q)+1. Indeed
divide out the invertible p-power modulo
q-1, then replace the exponent gap k
by min(k,f-k), using multiplication by
a p-power modulo q-1 if needed. Fixing
one point of the fiber therefore bounds
its size on the coset by sqrt(q)+2.
Adding the exceptional Bruhat cells
bounds the whole fiber fraction by

    (|W|-1)/q + (sqrt(q)+2)/q.

A central quotient multiplies this bound
by at most its center kernel size, bounded
for a fixed root system. Thus at fixed
absolute rank no split simple family
admits a cover with a fixed number of
cubics over arbitrarily large fields.

The same count applies to ³D₄(q) with
the inner and field actions. Its highest
absolute root is fixed by the diagram
twist, so its root group has F_q
parameters and has the usual opposite
rank-one root subgroup. Its relative
Bruhat decomposition has twelve cells,
indexed by the Weyl group of type G₂.
The largest cell is at least q times
as large as each other cell: each
relative simple reflection has weight
q or q³, from the sizes of the relative
root groups. The rational representative
of the longest element sends the chosen
absolute highest root to its negative.
Use 11/q for the exceptional fraction
and the same root-pair collision bound.
[Triality root groups and its relative Weyl group](https://pages.uoregon.edu/kantor/PAPERS/kantormagaard.pdf)

## Ordinary diagram twists and Suzuki groups

For an ordinary diagram twist (types ²A, ²D, ²E6
and ³D4), use the same highest absolute root in the
simply connected group. The pinned diagram
permutation fixes both the highest root and its
negative. The Frobenius with diagram twist acts
on their parameters by q-th power, up to fixed
scalar multipliers. The two multipliers are
reciprocal by the root SL₂ relations. Rescaling
the two root parameters by reciprocal scalars
over the algebraic closure identifies the
fixed points on the rank-one subgroup with the
usual image of SL₂(F_q). In particular the
trace collision test is unchanged.

In the rational Bruhat decomposition the Weyl
indices are the diagram-fixed Weyl elements.
The absolute longest element is one of them
and sends the highest root to its negative.
Each rational cell has size |B(F_q)| times
q raised to the absolute length of its Weyl
index, by counting the rational points of
its unipotent factor. The largest cell is
therefore at least q times as large as any
other. The bound from the split case carries
over for the coefficient actions that are
compositions of inner, diagonal, field and
pinned diagram actions on the rational group.
[Steinberg, Lectures on Chevalley Groups, Chapter 11](https://www.math.utah.edu/~ptrapa/math-library/steinberg/steinberg-yale-notes.pdf#page=176)

The Suzuki case admits a different rank-one
collision test. In Sz(q), q=2^(2m+1)>2,
take X to be the center of the Sylow
2-subgroup U in a point stabilizer B of
the Suzuki–Tits ovoid. The subgroup X
has order q and exponent two. Every
nonidentity element of X fixes just the
point fixed by U, since U is regular
on the remaining q² points. Field
automorphisms preserve the standard X.
[The Suzuki root groups and field action](https://www.ma.huji.ac.il/~alexlub/PAPERS/Presentation%20of%20Finite%20Simple%20Groups%20A%20Quantitative%20Approach/Presentation%20of%20Finite%20Simple%20Groups%20A%20Quantitative%20Approach.pdf#page=29)
[The ovoid action and its point stabilizer](https://ueaeprints.uea.ac.uk/id/eprint/18031/1/Regular_orbits_of_cyclic_subgroups_in_permutation_representations-2002.pdf#page=13)

For inner and field coefficient actions,
on each input coset gX the second and
third transported subgroups are conjugates
of X, with a uniform relative conjugator
when g is uniform. Their fixed points
are distinct except for the fraction
|B|/|Sz(q)| = 1/(q²+1) of input cosets.
Two nontrivial involutions with distinct
unique fixed points cannot commute:
each commuting permutation must preserve
the unique fixed point of the other.
Their product therefore cannot have
order at most two. But a collision of
two distinct inputs would give just
such a product on the right of the
three-factor rearrangement, conjugate
to a nontrivial involution on the left.
Consequently the fiber fraction is at
most 1/q+1/(q²+1). This supplies the
field bound for Suzuki sections without
using an absolute root fixed by the
exceptional twist.

## Collision bounds in the two Ree families

For the small Ree group put q=3t² with
t=3^m and use X=Z(U) in its standard
seven-dimensional representation. Write
γ(a) for the element S(0,0,a) of X, and
Υ for the antidiagonal Weyl representative.
The point stabilizer B normalizes X and the
rank-one Bruhat cell outside B makes the
transported pair conjugate to X and X^Υ.
The exceptional fraction is 1/(q³+1).
The field and torus actions on the additive
parameter of X are Frobenius powers and
scalar multiplications, respectively.
[Bäärnhielm, equations (3.3)–(3.5) and Proposition 3.1](https://arxiv.org/pdf/1206.0411)

The trace of γ(a)γ(b)^Υ minus the trace
of the identity is

    ab + (ab)^(2t).

For verification, the nonzero positions of
γ(a)-I above the diagonal, in the order
(1,4), (1,6), (1,7), (2,5), (2,7),
(3,6), (4,7), have coefficients
-a^t, -a, -a^(2t), -a^t, a, a^t, -a^t.
Pair each with the reflected position for
γ(b)-I. The terms of degree (t,t) cancel,
the terms of degree (1,1) sum to -2ab=ab,
and the remaining term is (ab)^(2t).

A collision forces this product to be
conjugate to an element of X and hence
to have the trace of the identity. Both
parameters are nonzero. Since
gcd(2t-1,q-1)=1, by reducing
4(q-1)=12t²-4 modulo 2t-1, the trace
equation forces ab=-1. The parameters
are nonzero multiples of Frobenius powers
of the difference of the two inputs.
As in the opposite-root SL₂ count, this
allows at most sqrt(q)+1 nonzero
differences from any one fiber point.
The overall fiber fraction is therefore
at most (sqrt(q)+2)/q+1/(q³+1).

For the large Ree group ²F₄(q), use
X=Z(U), where U is the unipotent radical
of the standard Borel. In the ambient
F₄ root system this is the fixed
subgroup of the product of the highest
long and highest short root groups.
In the usual coordinates these roots
are e₁+e₂ and e₁. Their plane contains
the closed B₂ subsystem on e₁,e₂.
The exceptional twist stabilizes that
subsystem and restricts to the Suzuki
twist there. Hence the subgroup generated
by the corresponding positive and
negative root groups has Suzuki fixed
points, with X the center of the
positive Sylow 2-subgroup. The longest
Weyl representative of F₄ sends both
roots to their negatives, so the pair
X and its opposite lies in this Suzuki
subgroup. [Description of the Ree Sylow center](https://www.math.univ-paris13.fr/~bobol/limz.pdf#page=48)

The Borel normalizes X, and the same is
true of the field action. In the largest
relative Bruhat cell the two transported
subgroups are conjugate to the opposite
pair just described. Nontrivial elements
of the opposite Suzuki centers are
involutions with distinct unique fixed
points in the Suzuki action, so they
cannot commute. Their product cannot be
conjugate to an involution even in the
larger group, since its order is unchanged.
Thus there are no collisions on those
input cosets. The relative Weyl group
has sixteen elements and the other
cells each have size at most 1/q times
the largest cell, by the Bruhat weights
q and q². This gives fiber fraction
at most 1/q+15/q. Both Ree estimates
apply with inner and field actions
and go to zero with q.

## Exceptional graph actions on split groups

The outstanding split actions that interchange root
lengths occur in characteristic two for type B₂
(or C₂) and F₄, and in characteristic three for
G₂. Instead of the single highest root group,
take X to be the product of the highest long and
highest short root groups. This is the center of
the positive unipotent group in these cases.
Its two additive coordinates are either preserved
or exchanged by the graph action, with scalars
and Frobenius powers on the individual coordinates.
The Borel normalizes X. On its largest Bruhat cell,
the transported pair is conjugate to X and the
corresponding opposite product, just as in the
single-root argument.
[Centers in characteristic two](https://www.math.univ-paris13.fr/~bobol/limz.pdf#page=48)
[The G₂ center in characteristic three](https://doi.org/10.1016/j.jalgebra.2014.06.003)

In the characteristic-two cases the two highest
roots and their negatives lie in a subsystem of
type B₂, with the highest long and highest short
roots of that subsystem as the chosen positive
pair. In the symplectic model of this rank-two
subsystem the two products are opposite shears
with symmetric 2-by-2 blocks of the form

    A = [[a,b],[b,0]],   C = [[c,d],[d,0]].

Indeed the highest long root gives the first
diagonal entry and the highest short root the
two off-diagonal entries. Two nonzero blocks
of this form cannot have AC=0: a block with
nonzero off-diagonal entry is invertible, and
if both are purely diagonal their first
entries have nonzero product. Thus opposite
nontrivial elements cannot commute. Here the
rank-two subgroup is the usual central image
of the subsystem group, and its symplectic
center has no nonidentity rational points in
characteristic two. A collision, however,
would force the product of the two opposite
involutions to be an involution. Hence there
are no collisions on the largest-cell cosets.
This bounds the fiber fraction by
1/q²+(|W|-1)/q, including the exceptional
graph actions.

For G₂ in characteristic three, write the
two parameters as (u,v), short and long,
respectively. In the seven-dimensional model
the matrices of the positive product have
the same entries as γ(a) used for the small
Ree group, with a^t replaced by u and a by v.
One way to verify the independent parameters
is to use the Chevalley root matrices of
Kemper, Lübeck and Magaard: their element
x_S(0,0,v) is X_short(v^t) X_long(v) in
the same basis. The entry polynomials of
the independent product are of bounded
degree. Equality on u=v^(3^m) for arbitrarily
large m implies entrywise equality of the
two bivariate polynomials, since the
monomials substitute to distinct powers
with degrees below 3^(2m+1) once m is large.
[Chevalley matrices and Ree fixed-point coordinates](https://www.math.cit.tum.de/fileadmin/w00ccg/algebra/people/kemper/KLM.pdf)

The trace difference for the product with
an opposite element of parameters (u′,v′)
is consequently vv′+(uu′)². A collision
requires this expression to vanish. Fix a
solution in the input coset and write
(h,k) for the difference of the two
F_q² inputs. There are at most 2q
differences with a zero coordinate.
For nonzero coordinates, the two opposite
elements have parameters obtained by
rescaling, taking Frobenius powers, and
possibly swapping h,k. When both swaps
agree, fixing h leaves an equation
k^(p^i+p^j) = C or k^(2(p^i+p^j)) = C,
where p=3 and C≠0. There are at most
2(sqrt(q)+1) solutions as in the rank-one
count. For different swaps one instead
gets an exponent p^j-2p^i or its negative
after separating the h terms. Its gcd
with q-1 is at most 2sqrt(q)+1: divide
out the invertible p-power, and use the
shorter cyclic exponent gap, obtaining
p^l-2 or 1-2p^l with l≤f/2.
Hence a largest-cell coset has at most
2q+2q(sqrt(q)+1) solutions for any target.
Its size is q², and the exceptional
Bruhat cells have fraction at most
(|W|-1)/q. This gives a bound tending
to zero also for the exceptional graph
actions in split G₂.

## Uniform radical index for finite cubic covers

Combine the preceding bounds as follows. If F
has an ordinary cover by r cubics, some
normalized automorphic cubic has density at
least 1/r. Bors's theorem then bounds the
alternating degrees and classical Lie ranks
of the composition factors. The exceptional
ranks are bounded by their finite root-system
list. There are finitely many sporadic groups
and finitely many small exceptions to the
usual Lie-type constructions.
[Bors, Theorem 1.2.2](https://arxiv.org/abs/1608.00131)

For the simple Lie-type families, the standard
automorphism description decomposes the actions
into inner-diagonal and field or diagram actions.
The highest-root argument handles split groups
with length-preserving diagram actions and
the ordinary diagram twists. The paired-root
argument handles the length-changing graph
actions in split B₂, F₄ and G₂ in the
exceptional characteristics. The Suzuki
and two Ree estimates use their inner and
field actions. Thus for each allowed rank
the maximal cubic fiber fraction tends to
zero as the field grows, uniformly over the
coefficient actions.
[Automorphism description, following GLS Theorem 2.5.12](https://londmathsoc.onlinelibrary.wiley.com/doi/10.1112/jlms.12935)

Take the quotient F/R by its solvable radical
and restrict its projected cover to its
socle S. Fix a coordinate of S isomorphic
to a simple factor L. In each equation, if
the three output inputs all come from that
same coordinate, use the maximal cubic fiber
fraction on L. If the variables instead
come from at least two coordinates, one
occurs exactly once and the fraction is at
most 1/|L|. In particular the cover forces
the sum of the r selected coordinate
fractions to be at least one. This bounds
the field size of every Lie-type factor
in S in terms of r. Only the factors of S
are needed for this step, not every factor
in an arbitrary composition series of F.

There are now finitely many possible types
of simple factors of S. By the nonconstant
varied-map bound they have a common maximal
coordinate fraction θ<1. Disjoint coordinate
counting gives r θ^ceil(k/7) ≥ 1 when
S has k factors. So S has bounded order,
and its trivial centralizer in F/R gives
an embedding of F/R into Aut(S). This
bounds [F:R] in terms of r alone, with
no field-size hypothesis.

There is also a local consequence. If G
is locally finite and admits such a cover,
consider its finite subgroups containing
all coefficients and targets. Each inherits
the cover. Choose an ultrafilter on these
subgroups containing every cofinal tail,
and let K consist of elements that belong
to the finite subgroups' radicals on a
set in the ultrafilter. The subgroup and
normality laws pass to K by intersecting
finitely many such sets. If G/K had more
cosets than the uniform index bound, take
that many pairwise distinct representatives.
Their differences would simultaneously
avoid the finite radicals on an ultrafilter
set, which contradicts the index bound.
Each finite set in K is contained in some
finite radical, so K is locally solvable.
This gives a normal locally solvable
subgroup of bounded index in G. The
argument supplies no uniform derived-length
bound for those finite radicals, which is
still needed to conclude a positive law
by the uniform-word method.

## The prime-to-three part of a dense shifted-cube case

Let F be a finite group with a cover by r true
shifted cube equations (xa_i)³=b_i. For at
least one equation the fiber has density at
least 1/r in F. Translation by a_i transfers
this to the ordinary cube fiber at b_i.
The dense-target bound applied with P=F
bounds the order of its normal closure N
in F in terms of r. Hence in F/N the
cube-one set has density at least 1/r.
This step needs no common outer action of
the shifts, since it uses just one dense
fiber on the whole finite group.

Now let M be a normal solvable subgroup of
F/N of order coprime to three. Some coset of
M has cube-one density at least 1/r. If
that coset is M itself, positivity forces
|M|≤r because the only cube-one element in
M is the identity. Otherwise choose a
cube-one element a in the coset. Every
cube-one element of Ma generates a Sylow
3-subgroup of M⋊⟨a⟩. Sylow conjugacy shows
that all are M-conjugate to a: after
conjugating the subgroup, the correct
generator is specified by its image in
the quotient of order three. The relative
cube-one density is therefore exactly
1/|C_M(a)|. Consequently |C_M(a)|≤r.
If a acts trivially, this already bounds
|M|. Otherwise conjugation by a is an
automorphism of order three with at most
r fixed points.

The finite-group prime-order automorphism
theorem then gives a nilpotent subgroup
of bounded index and class in M. Passing
to its core and using solvability bounds
the derived length of M in terms of r.
The assertion also applies to a solvable
normal section of order coprime to three
in F/N: first project the dense cube-one
set to the quotient by its lower term.
In particular the soluble prime-to-three
radical is uniformly controlled, even
without a nilpotency assumption. A lift
across the bounded-order N adds only a
bounded amount to derived length for
solvable preimages. Sections divisible
by three are not covered by this argument.
[The prime-order fixed-point theorem and its finite-group reductions](https://eprints.maths.manchester.ac.uk/1893/1/eart072.pdf)

## Chief-factor counting bounds Fitting height for shifted covers

Let a coset of a normal solvable subgroup R in a
finite group have cube-one density δ>0. Choose
a cube-one element in the coset and refine R
by a chief series inside the group generated
by R and this element. We will choose a
possibly different cube-one representative a
of the same coset using the following count.

Consider the tree of lifts through the series,
retaining only nodes that extend to an actual
cube-one element. Choose uniformly among
the retained children at each level, starting
from the chosen coset of R. For each leaf,
the product of the retained fractions along
its path is the probability of that leaf
under unconditioned uniform sampling divided
by its probability under this tree sampling.
Averaging these products over the tree
sampling gives exactly δ. Some representative
a therefore has product at least δ.

On a layer V along this path, use the image
of a as a cube-one lift. All potential
cube-one children are its translates by
the kernel of I+α+α² on V, where α is
conjugation by a. The retained fraction
is at most the reciprocal of the size of
the norm image. On a prime-to-three layer
the latter size is |C_V(a)|, since the
norm divided by three is projection to
the fixed space. We conclude that for
this single a, the product of |C_V(a)|
over all prime-to-three chief factors
is at most 1/δ. On the 3-layers the same
product bound also counts the images
of the modular norm operators, even
though it does not count fixed points.

Any a-invariant elementary abelian
prime-to-three section of R inherits
a filtration by subquotients of these
chief factors. Use intersections with
the numerator subgroup of the section
and project modulo its denominator.
Fixed-point counts on each inherited
piece are at most those on the original
chief factor, since the action is
coprime and fixed points are exact on
abelian modules. Their product bounds
the fixed-point count on the section
by 1/δ. Thus if conjugation by a has
order three on R, Khukhro's theorem
on noncoprime automorphisms bounds
the Fitting height of R in terms of δ.
If the action is trivial, |R|_{3′}≤1/δ,
and the core of a Sylow 3-subgroup has
index bounded by floor(1/δ)!, which
also bounds the Fitting height.
[Khukhro, Corollary 1.3](https://arxiv.org/abs/1501.02071)

For a finite group covered by r true
shifted cube equations, first use the
bounded normal closure reduction for a
dense target. The resulting quotient has
cube-one density at least 1/r. A coset
of its solvable radical has at least that
density, so the argument bounds the
radical's Fitting height. Pulling back
across the bounded normal closure also
bounds the original soluble radical's
Fitting height. This reduces the
unbounded derived-length issue to its
nilpotent layers.

In fact the chief series can be chosen
to refine the Fitting series and the
Sylow factors of each of its layers.
On a prime-to-three Sylow factor, the
fixed-point count of this same a is
the product of the counts on the
chosen chief factors, by coprime
lifting. It is at most r. The
prime-order fixed-point theorem then
bounds the derived lengths of those
Sylow factors. Only the 3-primary
factors of the finitely many nilpotent
layers still require a bound.

## Derived length for dense cube-one cosets and shifted covers

There is a density threshold below one above which
a cube-one coset of a finite solvable group forces
its underlying subgroup to have class at most
three. Let aP be such a coset and choose its
representative a to be cube-one. In coordinates
on P the test is x α(x) α²(x)=1 with α³=I.
Write ρ for its density.

In the proof of the splitting automorphism
theorem, applying the norm equation at
g, h, h^(-1) and h^(-1)g gives

    [g,h] = [α(g^(-1)), α²(h^(-1))].

Apply this relation three times, each time
to the pair on the right. If the requisite
norm equations hold, α³=I gives
[g,h]=[g^(-1),h^(-1)]. Equivalently hg
and gh commute. Substituting g=xy and
h=y^(-1) gives the 2-Engel relation.
[The calculation in Nagy and Valsecchi, Theorem 3.2](https://doi.org/10.1017/S0017089504001788)

For independent uniform g,h, every one
of the twelve arguments where the norm
equation was used is uniform in P.
Thus the 2-Engel probability is at least
1-12(1-ρ). In a finite solvable group
that probability is at most 3/4 unless
the 2-Engel law holds everywhere. Hence
if ρ≥49/50, P is 2-Engel and has class
at most three. This reasoning also applies
if α is trivial.
[The solvable 2-Engel probability gap](https://arxiv.org/abs/1809.02997)

To turn this near-full threshold into a
bound at arbitrary positive density δ,
take a cube-one coset of a finite solvable
normal subgroup R with density at least δ.
Choose a chief series from R to 1 in the
group generated by R and a representative
of the coset. At level i let D_i be the
maximum cube-one density in a coset of the
i-th subgroup lying inside the original
coset. The D_i are nondecreasing from at
least δ to 1.

For levels i≤j, take a coset attaining D_i
and subdivide it into cosets at level j.
Each child has density at most D_j, and
any child with positive density projects
to a cube-one point modulo the level-j
subgroup. Thus the projected cube-one
density on this section coset is at
least D_i/D_j. If D_j/D_i≤50/49, the
section between those levels has class
at most three by the threshold argument.
Partition the sequence of levels into
bands according to the integer part of
log_(50/49)(D_i/δ). The levels in each
band are consecutive and give a class-at-
most-three section. A transition between
bands is one chief factor, hence abelian.
There are boundedly many bands in terms
of δ, so R has uniformly bounded derived
length. This uses actual cube-one density,
including in the modular layers.

Now let G be locally finite and covered
by r true shifted cube equations with
arbitrary targets. Every finite subgroup
F containing the coefficients and targets
inherits the cover. The bounded dense
target reduction produces a quotient by
a bounded-order normal subgroup in which
the cube-one density is at least 1/r.
Some coset of the image of the solvable
radical has at least that density. The
band argument bounds its derived length,
and restoring the intersection with the
bounded normal subgroup gives a uniform
bound for the original radical too.
Its index is bounded by the finite
cubic-cover index result. Thus the same
uniform word Q, iterated a bounded number
of times after an input power of bounded
degree, gives a positive identity in
every F and hence in G. The reduction
uses true shifted cubes. Independently
twisted cubics are still open here.

## The near-full argument for independently twisted cubics

Let P be finite solvable, and let S be the
identity fiber of x α(x) β(x) for two
automorphisms α,β of P. Suppose its density
ρ is at least 49/50. First the automorphisms
commute. Whenever x and α(x) lie in S,

    αβ(x) = (α(x) α²(x))^(-1) = βα(x).

The equalizer of the two automorphisms αβ
and βα is a subgroup. The displayed equality
holds on at least a fraction 2ρ-1>1/2, so
the subgroup is all of P.

The pair calculation for an arbitrary
normalized triple gives

    [g,h] = [α(g^(-1)), β(h^(-1))]

whenever g, h, h^(-1), and h^(-1)g all
lie in S. For clarity, the conditions on
h and its inverse imply h commutes with
α(h), by equating the inverse of the
equation at h with the equation at
h^(-1). The equations at g and h^(-1)g
give

    [g,h] = α(g) β(h) α(g)^(-1) α(h) h.

Since α(h)h = β(h)^(-1), this gives the
pair identity. The same inverse condition
on h is needed in the shifted-cube
specialization above.

Cycle the three factors to get two more
normalized triples, with automorphism
pairs (βα^(-1), α^(-1)) and
(β^(-1), αβ^(-1)). Their identity fibers
are α(S) and β(S), respectively.
Apply the pair identity first for the
original triple, then for these two
triples, each time to the pair just
obtained. The first coordinate action
composes to the identity, and the second
does too because α and β commute.
There are three inversions in each
coordinate. Thus the resulting equality
is [g,h]=[g^(-1),h^(-1)]. Each of the
twelve tested arguments is uniform for
independently uniform g,h, since the
transformed coordinate pairs remain
independent and uniform. The 2-Engel
probability is again at least
1-12(1-ρ)>3/4, so P has class at most
three by the solvable gap theorem.

The density-band argument therefore
applies to any dense ordinary cubic in
a finite solvable normal subgroup.
On a coset of a section between two
levels, if the projected fiber is
nonempty, translate its input by a
solution and remove its target. The
result is a normalized product with
two possibly independent automorphisms
of the section, induced by conjugation.
Its density is at least the ratio of
the two level maxima as before. Each
band gives a class-at-most-three
section, and each transition contributes
one abelian chief factor.

In a finite group covered by r ordinary
cubics, restrict the cover to its
solvable radical and pick a fiber of
density at least 1/r there. Use a
chief series inside the radical with
all terms normal in the ambient group.
The bands bound the derived length of
the radical solely in terms of r.
The earlier index bound applies to
this same cover. Consequently for
any locally finite group with a cover
by r ordinary cubics, use the same
input power and the same iterates of
Q in each finite subgroup containing
the coefficients and the input.
This gives a single global positive
identity for the entire locally
finite group, even with independently
chosen intervening coefficients.

## Mixed degrees and the limit of the radical-index method

The cubic index bound needs just one dense ordinary
cubic fiber of density δ, rather than a full cubic
cover. Bors's degree-three automorphic fiber theorem
still bounds alternating degrees and Lie ranks.
Project the dense fiber to the radical-free quotient,
where its density can only increase. In some coset
of the socle its relative density is at least δ.
Translate the input by a solution in that coset
and remove the target. On the socle this is again
an automorphic cubic, since the socle is normal.
In the previous coordinate argument replace the
cover condition by the single fiber lower bound δ.
It still bounds all socle factor orders, and the
disjoint-coordinate estimate bounds their number.
So the radical index is bounded in terms of δ.
The same averaging on radical cosets and the
density-band argument bound its derived length.

A dense ordinary quadratic also bounds both
quantities, by the inversion theorem used above.
A dense linear fiber bounds the size of the
whole group since it contains a single input.
It follows that any cover of a locally finite
group by ordinary positive equations of degrees
at most three gives a global positive identity,
even with different degrees. More generally
the same holds if the subfamily of degrees at
most three covers a fixed positive fraction
in every finite subgroup containing the
coefficients. The orbit polynomial Q can
still use the full cover, including all
higher degrees.

For a normalized quartic x α(x) β(x) γ(x),
a first near-full calculation differs from
the cubic one. If both x and x^(-1) pass
the identity test, then with A=α(x),
B=β(x) one has xAB=BAx. Equivalently
B^(-1)(xA)B = x^(-1)(xA)x, so xA commutes
with Bx^(-1). A fiber of density ρ thus
forces this relation on at least 2ρ-1 of
the inputs. This is a relative commutation
relation involving two coefficient actions.
It does not provide the two-variable Engel
relation used in the cubic argument.

An extension of the uniform radical-index
bound to all positive degrees is impossible.
For instance let F_n be the tuples in S5^n
whose coordinates all have the same parity,
and fix a tuple a of transpositions. The
odd permutations of degree five have orders
2, 4 or 6. Hence the two shifted degree-12
tests x¹²=1 and (xa)¹²=1 cover F_n, by
using the first on the odd coset and the
second on the even coset. The solvable
radical is trivial: its intersection with
A5^n is trivial and hence it centralizes
A5^n, which has trivial centralizer in F_n.
The radical index grows with n. The cover
does imply a positive identity, namely
(x²a)¹²=1, since x² always has even parity.
Thus a proof in arbitrary degrees will
need another way to handle finite groups
with large radical index.

## The quartic obstruction and a replacement for derived length

A uniform derived-length conclusion from a
near-full quartic fiber is false even with no
coefficient actions. The finite free Burnside
groups B(d,4) have x⁴=1 everywhere and have
unbounded derived length as d grows. Their
positive law already has bounded degree, so
the obstruction concerns which invariant to
use in the density-band method.
[Bounds in the restricted Burnside problem, exponent-four examples](https://doi.org/10.1017/S144678870000121X)

For a quartic formed by repeating an identical
quadratic block, there is a reduction. Write
the equation as P(x)²=b, with P quadratic.
If b has at most m square roots, a fiber of
density δ gives a quadratic fiber of density
at least δ/m. This gives the quadratic
structural bounds for finite quotients.
In a periodic group all of whose elements
have odd order, any square root of b lies
in ⟨b⟩, since squaring is invertible on a
cyclic odd-order group. The root is unique,
so the original test is exactly a quadratic
equation with that root as target. In
particular mixed covers by degrees up to
three and repeated quadratic blocks give
a global positive identity on locally
finite odd-order groups.

For the unrestricted quartic, the density-band
method can use bounded exponent of a section's
derived subgroup in place of bounded derived
length. Indeed the uniform polynomial Q from
the cover maps U into U′ for each invariant
subgroup U. If V ≤ U is invariant and
(U/V)′ has exponent dividing e, then the
single word Q(x)^e takes U into V.
It therefore suffices to find a uniform
bound on those derived exponents in the
near-full section argument. Each transition
between bands is abelian, so Q itself
handles that transition. If both the number
of bands and their exponent bounds are
uniform, take a common multiple E of
the exponent bounds and iterate the single
word Q(x)^E down the series. This avoids
choosing new coefficient constants for
the different sections or finite groups.
The actual bound on derived exponents for
near-full arbitrary quartics remains to
be proved.

## Derived exponent can grow even on a full quartic coset

The proposed bound on the exponent of the derived
subgroup also fails for true shifted fourth powers.
Let A=(Z/2^n Z)², and let t of order two act by
inversion on A. Put P=A⋊⟨t⟩. Let a of order
four act on A by the rotation J with rows
(0,-1), (1,0), and fix t. This defines an
action on P because J commutes with inversion.
In G=P⋊⟨a⟩, every element of Pa has fourth
power one. Indeed on a coset of A it is
v t^ε a, and the action of t^ε a on A
is (-1)^ε J. Its fourth power is the
identity and its four-term norm is zero,
since its square is -I. On the other hand,
P′=2A and G′ contains 2A, whose exponent
is 2^(n-1). The same example gives a full
cover of G by four shifted fourth powers:
translate each coset of P to Pa using
the appropriate power of a. A positive
identity is (x⁴a)⁴=1 because x⁴ lies in P.
Thus even a full coset permits unbounded
derived exponent, while the example has
a uniform bound on derived length.

There is a complementary special case
where the exponent argument does work.
Let P=A⋊H with A abelian and H of exponent
dividing four. Let a have order four,
act by inversion on A and centralize H,
and suppose (xa)⁴=1 for all x in P.
For h in H write T for its action on A.
The norm on Ah gives
(I+T²)(I-T)=0. Applying the same equation
at h² gives 2(I-T²)=0. Multiplying the
first relation by 2 and using the second
one shows 4(I-T)=0. Hence [A,H] has
exponent dividing four. Since
P′=[A,H]⋊H′, its exponent divides
sixteen. The rotation example shows
that replacing the inversion action
by an arbitrary order-four action
invalidates this conclusion.

## A uniform leading-commutator bound for full quartic cosets

Suppose a finite nilpotent group P admits a splitting
action α with α⁴=I, so x α(x) α²(x) α³(x)=1
throughout P. On each lower central layer its
additive norm I+α+α²+α³ is zero. Let L be the
lower-central graded Lie ring of P and extend its
scalars to Z[i]. The extension embeds L because
Z[i] is free on 1,i over Z. On the extended ring
write E_j for the additive eigenspace
α(x)=i^j x, indexed modulo four. Their brackets
respect addition of indices. They need not be
a direct sum inside the extension.

Instead form the external graded Lie ring of
these eigenspaces, using the same bracket on
homogeneous elements and putting its value in
the component given by the index sum. Jacobi
holds since every term of a homogeneous Jacobi
relation belongs to that same component and
is zero in the original ring. The sum map from
the external ring to the extension is a Lie
homomorphism. Its degree-zero component E₀
is killed by 4, since the norm is zero and
is multiplication by 4 there. Hence the
subring obtained by multiplying the external
ring by 4 has zero degree-zero component.
Kreknin's graded Lie ring theorem bounds its
derived length by an absolute k.
[Kreknin's theorem for graded Lie rings](https://www.cambridge.org/core/books/abs/pautomorphisms-of-finite-pgroups/regular-automorphisms-of-lie-rings/66CAA916BAC6024512E78C980BCE3D28)

For every x in the scalar extension,

    4x = sum_j sum_(s=0)^3 i^(-js) α^s(x).

The j-th inner sum belongs to E_j, by
cyclically shifting s. Thus the image of
the scaled external ring contains 16L.
We obtain (16L)^(k)=0, or equivalently
16^(2^k) L^(k)=0. This accommodates both
the exponent-four case, where 16L is
zero, and the large-exponent metabelian
rotation examples.

Equivalently, if x_i belongs to γ_(w_i)(P)
for each of the 2^k inputs to the balanced
derived word δ_k, then

    δ_k(x_1^16,…,x_(2^k)^16) ∈ γ_(1+sum_i w_i)(P).

Indeed the leading commutator in degree
sum_i w_i is exactly the corresponding
Lie bracket of the scaled images. This
gives a uniform gain of one lower-central
step, with no bound on the class of P.
It controls leading commutators and does
not supply a bounded number of steps to
reach the identity in groups of growing
class.

## Derived descent from bounded generators of fixed points

Let P be a finite 2-group and α an automorphism of order dividing four
with x α(x) α²(x) α³(x) = 1 for every x in P. For s ≥ 0 let U be
the characteristic subgroup generated by the 2^s-th powers in P.
Suppose C_U(α) can be generated by d elements. Each fixed point
satisfies x⁴ = 1, so |C_U(α)| ≤ |B(d,4)| by Sanov's finiteness
theorem. [Groups of exponent four](https://academic.oup.com/book/53021/chapter-abstract/421966441)

If the restriction of α to U has order two or four, Khukhro's theorem
for finite p-groups with an almost regular automorphism gives a
subgroup T of bounded derived length and index bounded in terms of
d. The coset action of U on U/T bounds the index of the core of T
by [U:T]!. The quotient by the core is a 2-group of bounded order,
so its derived length is bounded, and the core inherits the bound
for T. If the restriction is the identity, U = C_U(α) already has
bounded order. Thus U has derived length bounded solely in terms
of d in all three cases.
[Almost regular automorphisms of finite p-groups](https://www.cambridge.org/core/books/abs/pautomorphisms-of-finite-pgroups/almost-regular-automorphism-of-order-pn-almost-solubility-of-pnbounded-derived-length/48E4854CFFBFE43994249B5B0F8C4F1C)

Apply this to a normal section P = R/V of an ambient covered group
when the automorphism induced by a full quartic coset gives the
splitting identity on P. Taking a 2^s-th power sends R into the
preimage of U. This preimage and the preimages of all the derived
terms of U are normal in the ambient group. The earlier uniform
positive cover operator Q sends each one into the next, since
each successive quotient is abelian. Hence Q iterated a bounded
number of times after the power map sends R into V. This replaces
the one-step lower-central gain with bounded descent on sections
where s and d are uniform. The remaining requirement for applying
this to unrestricted quartic sections is a uniform bound on the
number of generators of these fixed groups for some fixed s, or a
different criterion that already gives bounded descent.

### A bounded-generator obstruction at every fixed power depth

Take N = 2^n, A = 𝔽₂[C_N] with cyclic shift T, and
P = A ⋊ ⟨t⟩ with t acting by T. The group P is generated by
t and one basis vector. Let J reverse the basis indices and set
α(v,t^j) = (Jv,t^(-j)). The relation JTJ = T^(-1) makes this
an involutory automorphism. For x = (v,t^j) the product x α(x)
lies in A, so (x α(x))² = 1. This is the full splitting
identity of length four.

Fix s and choose n > s. Write U for the subgroup generated by
the 2^s-th powers. Comparing the 2^s-th powers of (v,t) and
(0,t) shows that U ∩ A contains the image of
1 + T + ⋯ + T^(2^s−1) = (T−1)^(2^s−1). In the
regular module 𝔽₂[z]/(z^N), with z = T−1, this image
has dimension N−2^s+1. It is J-invariant because
J(T−1)J = T^(-1)−1 = T^(-1)(T−1) in characteristic two.
The restriction of J−1 squares to zero, so the fixed
subspace of this image has dimension at least (N−2^s+1)/2.
The image of C_U(α) in P/A has size at most two, because
α inverts the cyclic quotient. Its kernel C_U(α) ∩ A is
elementary abelian and contains that fixed subspace. By the
Schreier bound, a group generated by d elements has any
subgroup of index at most two generated by at most 2d
elements. Thus d grows without bound with n for every fixed s.

The same two-generator group also gives exact order four.
Let j implement J in the extension A ⋊ (⟨t⟩ ⋊ ⟨j⟩) and set
a = e₁j, where e₁ is the basis vector with index 1. Then
a² = e₁ + e₋₁ and a⁴ = 1. For N ≥ 4 the vector a² is
not invariant under T, so conjugation by a has exact order
four on P. For any x in P, the permutation image of xa
is a reflection and (xa)² belongs to A. As A is elementary
abelian, (xa)⁴ = 1. Conjugation by a still acts by J on
A and by inversion on P/A, so the same fixed-subgroup
generator bound applies at every depth s. Bounded generation
alone thus cannot supply the hypothesis of the descent
criterion, even for an exact order-four action on two
generators. The groups are metabelian.

The reflection calculation is the exponent-two base case
of Jiang Yang's wreath construction. With exponent-four
bases his construction gives exact order eight and
unbounded derived length on two-generator groups, so
those larger-order examples alone leave the order-four
power-subgroup question open.
[Unbounded derived length for finite p-groups with a splitting automorphism](https://arxiv.org/html/2611.38799v1)

## Power subgroups when the induced action is an involution

Let U be an α-invariant subgroup on which a full splitting action
has order dividing two. Then (x α(x))² = 1 for every x in U.
Write Ω₁(U) for the characteristic subgroup generated by elements
whose square is one. On U/Ω₁(U), the induced automorphism is
inversion. Inversion is an automorphism only on an abelian group,
so U′ ≤ Ω₁(U). This bounds the derived length of U by one plus
that of Ω₁(U) whenever the latter is bounded.

In particular let P be a powerful finite 2-group, meaning
[P,P] ≤ P⁴, and put U = P². Fernández-Alcober's theorem gives
exponent at most two for Ω₁(P²), since P² is cyclic over itself.
Consequently U is metabelian if α² is trivial on P². This covers
involutory actions on P and also order-four actions whose squares
are trivial on the square subgroup. The bound is independent of
the size and generator count of the fixed subgroup.
[Omega subgroups of powerful p-groups](https://arxiv.org/abs/1108.0521)

For a normal covered section P = R/V satisfying these hypotheses,
the square map lands in the preimage of U. Two iterations of the
positive cover operator Q then land in V by the two abelian
sections of U. For order-four actions in general the same
argument applies on C_P(α²), on which α acts as an involution,
but that centralizer alone need not contain the power subgroup.

### Bounded displacement of the squared action

Let P be a powerful finite 2-group, U = P², and α a full quartic
splitting action. Suppose that x⁻¹α²(x) has order at most 2^j for
every x in U. Put N = Ω_j(U), the subgroup generated by all elements
of U of order at most 2^j. In particular this hypothesis holds if
α² is induced by conjugation by an element of P of order at most
2^j, by Fernández-Alcober's commutator order bound.
[Omega subgroups of powerful p-groups, Theorem 1(i) and (iv)](https://arxiv.org/pdf/1108.0521)

In any quotient of P by a normal subgroup contained in U, the
image of U is still the square subgroup of a powerful 2-group.
Its subgroup generated by involutions is therefore elementary
abelian. Starting with U, quotient successively by the subgroup
generated by involutions in the current quotient. The resulting
normal series has elementary abelian factors, and after j steps
its kernel contains every element of order at most 2^j in U.
Hence N has derived length at most j. On U/N the induced action
is involutory and still satisfies the splitting identity. As U/N
is a square subgroup of a powerful group, the preceding argument
makes U/N metabelian. Thus U has derived length at most j+2.
For a normal covered section with these hypotheses, squaring
followed by j+2 iterations of Q gives descent across the section.

### Unbounded displacement in nonabelian powerful square subgroups

For n ≥ 6, put R = (ℤ/2^nℤ)[i] with i² = −1 and let
B(v,w) be the determinant of two vectors in R². On R² × R use
the multiplication

    (v,z)(w,u) = (v+w, z+u+4B(v,w)).

Bilinearity gives associativity, and alternation gives inverse
(−v,−z) and powers (kv,kz). Commutators are central and have
values (0,8B(v,w)), which are fourth powers. Thus this finite
2-group P is powerful. The map α(v,z) = (iv,−z) is an
automorphism because B(iv,iw) = −B(v,w). It has exact order four.
In the four-term norm, the vector coordinates are v, iv, −v,
and −iv, with zero sum. All pair determinants vanish since
the vectors are multiples of v, and the central coordinates
also sum to zero. This proves the full splitting identity.

We have P² = (2R)² × 2R. For x = (2e₁,0) in P², the
displacement x⁻¹α²(x) = (−4e₁,0) has order 2^(n−2).
The commutator of (2e₁,0) and (2e₂,0) is (0,32), of
order 2^(n−5). Both orders grow without bound. At any fixed
power depth the same calculation with 2 replaced by 2^s
gives unbounded displacement and unbounded commutator order
as n grows. Thus bounded displacement and bounded derived
exponent both fail even within powerful groups at every fixed
power depth. The entire family has class two and so still
satisfies a uniform derived-length bound.

## Exact derived-length bound for uniform pro-2 lifts

Let U be a uniform pro-2 group with a continuous automorphism α
of order dividing four satisfying the full quartic splitting
identity. Write L = log(U) for its powerful integral Lie lattice
under Lazard correspondence and V = ℚ₂ ⊗ L. The group operation
on L is given by the convergent Baker–Campbell–Hausdorff series.
[The Lazard correspondence for uniform groups](https://doi.org/10.1017/S0013091524000634)

For X in L, apply the splitting identity to exp(tX) for t in
ℤ₂ and differentiate the logarithm of the norm at t = 0.
The linear term is (1 + α + α² + α³)X, so this operator vanishes
on V. In particular its fixed space is zero since the operator
acts as multiplication by four there. Over ℚ₂(i) the eigenspaces
give a ℤ/4 grading with zero component in grade zero. Kreknin's
theorem gives derived length bounded by an absolute k.
[Kreknin's graded Lie ring theorem](https://www.cambridge.org/core/books/abs/pautomorphisms-of-finite-pgroups/regular-automorphisms-of-lie-rings/66CAA916BAC6024512E78C980BCE3D28)

To transfer the bound, let V_j be the j-th derived ideal of V.
Each ideal is a closed subspace. If X and Y in L lie in V_j,
the logarithm of [exp X,exp Y] lies in V_(j+1): its convergent
commutator series consists of brackets with at least two
entries in V_j. The lattice intersections with these ideals
also define subgroups by the product series. Inductively the
j-th group derived subgroup lies in exp(L ∩ V_j). Thus U has
derived length at most k, and so does every finite quotient of U.

This establishes bounded descent for a finite covered section
if its quartic action is induced from a full splitting action
on a uniform pro-2 lift. A lift of the underlying group alone
does not give the needed norm identity upstairs. A quantitative
analogue would start with a norm that vanishes only modulo an
open subgroup and bound how far down the same commutator
calculation forces the derived word to vanish.

### Finite quotients of uniform groups with a lift of the action

The lift need only have order dividing four. Let L = log(U)
as above, and suppose the norm is trivial in U/U^(2^n), with
n ≥ 2. Then the image of U^16 in that quotient has absolutely
bounded derived length.

Extend scalars to S = ℤ₂[i] and form the external graded
lattice E of the four eigenspaces in L_S. Give E the
bracket {X,Y} = [X,Y]/4, component by component. This is
integral since L is powerful and dividing by 4 preserves
the eigenvalue in the torsion-free lattice. Let σ be the
sum map. It preserves the bracket when L_S is given the
same rescaling. If X in L is fixed, the norm of exp X is
exp(4X). Consequently the image of the grade-zero component
is contained in 2^(n−2)L_S. This follows over S by writing a
fixed vector in its two fixed ℤ₂ components. Reduction of σ
modulo 2^(n−2)L_S preserves the rescaled Lie bracket.
Its kernel contains the ideal I generated by grade zero.
By Kreknin's theorem, E/I has derived length at most k
for an absolute k. With D = 4E it follows that its k-th
derived lattice D_k for the rescaled bracket lies in 4I.
The Fourier projectors give σ(E) ⊇ 4L_S, so σ(D) ⊇ 16L_S.

For the transfer to groups use the BCH series on E with
the original bracket, four times the rescaled bracket.
Here is the integrality estimate needed even where D_j
is not saturated. In degree m of the associative expansion
of log of a product of formal exponentials, the coefficients
have denominators with 2-adic valuation at most m−1.
Indeed, in a term of log(1+Z) with j nonconstant factors,
the exponential factorials lose at most m−j powers of
two, and the factor 1/j loses at most j−1. By the
Dynkin–Specht–Wever identity, turning those monomials into
nested brackets costs a further v₂(m). Replacing the
original brackets by rescaled brackets produces the
factor 4^(m−1), so all resulting coefficients are
integral and their valuations tend to infinity with m.
[Dynkin–Specht–Wever identity](https://arxiv.org/abs/2407.20718)

Thus exp(D_j) is closed under products and inverses, and
its group commutators lie in exp(D_(j+1)). For commutators
the degree-one term vanishes, and every nested rescaled
bracket of degree at least two on D_j lies in D_(j+1).
The lattices are closed because they are submodules of a
finitely generated ℤ₂-module. The sum map is compatible
with BCH for the original brackets. A commutator word
δ_k evaluated on exp(16L) can therefore be lifted to
exp(D), where its logarithm lies in D_k. Its image has
logarithm in σ(4I) ⊆ 2^n L_S. Intersecting with L gives
2^n L, so the word vanishes in U/U^(2^n).

The result applies to normal covered sections admitting a
uniform lift by a power quotient with an order-four lift of
the action. The positive descent is x ↦ x^16 followed by
k iterations of Q. A general finite powerful 2-group
need not come with a lift of this form.

### Quotients by kernels with unequal depths

The same bound holds for U/K when K is an α-invariant
closed normal subgroup and M = log(K) is a ℤ₂-Lie ideal
in L for the original bracket. The ideal can have different
depths in different directions. In particular we need no
condition [M,L] ≤ 4M for the rescaled bracket on L itself.

Use the same D = 4E with the rescaled bracket. In the
fixed lattice, the norm calculation now gives 4X ∈ M for
each fixed X ∈ L. Thus σ(D₀) ⊆ M_S, where D₀ is the
grade-zero component of D and M_S is the scalar extension
of M. The preimage of M_S under σ restricted to D is an
ideal for the rescaled bracket on D: if σ(Y) ∈ M_S and
Z ∈ D, write σ(Z) = 4z with z ∈ L_S. Then

    σ({Y,Z}) = [σ(Y),z] ∈ M_S.

Therefore the graded ideal of D generated by grade zero
is contained in that preimage. Quotienting D by the graded
ideal and applying Kreknin gives σ(D_k) ⊆ M_S with the same
absolute k. The BCH denominator estimate for D and its
derived lattices is unchanged. The logarithm of δ_k on
exp(16L) now lands in M_S ∩ L = M, proving that the image
of U^16 in U/K has derived length at most k. This recovers
the common-depth case and handles actions with an
order-dividing-four lift through an arbitrary invariant
Lie ideal kernel. It leaves open how to supply such a
uniform lift and kernel for a general finite powerful
section with its given action.

### Constructing lifts from finite Lie presentations

Suppose a finite section is given on the additive set A of a
finite nilpotent ℤ₂-Lie ring with bracket b, by the BCH product
for the bracket 4b. Here the coefficients are evaluated as
integral coefficients in b, using the denominator estimate
above. Suppose also that the splitting action α preserves b
and has order dividing four.

Let c be the nilpotency class of (A,b). Take the free nilpotent
ℤ₂-Lie ring F of class c on a finite list of generators indexed
by the elements of A. Evaluation on those elements gives a
surjection f onto (A,b). The Hall basis through degree c makes
F a finite free ℤ₂-module. Permuting the generators by the
action of α on their indices induces an automorphism of F of
order dividing four, and f intertwines the two actions.
[Hall bases for free Lie rings](https://doi.org/10.1112/blms.70041)

Scale the bracket of F by four to obtain a powerful Lie
lattice. Its BCH group is uniform, and f induces a group
surjection onto the BCH group on A, with logarithmic kernel
ker f. This kernel is an invariant Lie ideal. Functoriality
here follows by evaluating each integral BCH coefficient
before and after f. The previous bound therefore applies
to the subgroup generated by sixteenth powers of the section.

If (A,b) is any finite ℤ₂-Lie ring, the same integral BCH
series for the bracket 4b converges on A because its
coefficients tend to zero 2-adically. Whenever the section
and action have this presentation, restrict to 4A, which
is exactly the set of fourth powers for the BCH law. The
restriction of b to 4A is nilpotent: its m-fold brackets
are contained in 4^m A, which vanishes for large m. Applying
the construction there bounds the derived length of the
subgroup generated by 64th powers of the original section.

Conversely, for a finite uniform quotient U/K with a Lie
ideal kernel M = log(K), the image of U^4 admits this form.
On (4L+M)/M use b induced by [X,Y]/4 for X,Y ∈ 4L.
The bracket descends because for X ∈ M ∩ 4L and Y = 4y,
one has [X,Y]/4 = [X,y] ∈ M ∩ 4L. The induced bracket is
nilpotent on the finite module since b(4L,4L) ⊆ 4(4L).
The lifted action preserves b, and the original group
law on the image of U^4 is BCH for 4b. The finite
presentation and uniform lift thus give essentially the
same criterion after passing to fourth powers.

### Obstruction to a presentation on the whole powerful section

In a BCH group for a bracket 4b on a finite ℤ₂-Lie ring,
every involution is central. A group involution is an
element X with 2X = 0. For the logarithm of its group
commutator with Y, only mixed words in X,Y occur because
the commutator becomes trivial on setting either to zero.
Degree two is ±4b(X,Y), which vanishes. For m ≥ 3 the
denominator estimate above gives a factor divisible by
2 in every nested b-bracket, since m−1−v₂(m) ≥ 1.
Each mixed bracket contains X and is killed by 2, so
every term vanishes. This argument also applies when b
is not nilpotent, by convergence.

There is a powerful finite 2-group with a full splitting
action of exact order four that violates this necessary
condition. Start with the central product of the
dihedral group of order eight and C₈, identifying the
central dihedral involution with z⁴ for a generator z of
C₈. Thus P has noncommuting involutions x,y, central z,
and [x,y] = z⁴. Its derived group lies in P⁴, so P
is powerful. Fixing x,y and inverting z defines an
involutory automorphism β. For g = x^a y^b z^c, with
a,b ∈ {0,1}, one has g β(g) = (x^a y^b)², an element
of order at most two. Hence β satisfies the full norm
of length four. Take the direct product with C₄² and
act on that factor by the quarter-turn (u,v) ↦ (−v,u).
This gives exact order four, with the full norm still
trivial and x,y still noncentral involutions.

Thus a proof via BCH presentations must account for
passing to powers or replace the presentation requirement.
In this example even the square subgroup is abelian,
so the obstruction at depth zero leaves the power-subgroup
approach open.

### The presentation can also fail on the square subgroup

A BCH presentation for 4b imposes a stronger restriction
than centrality of involutions. If X has group order 2^h,
then every commutator with X has order at most 2^max(h−2,0).
In the logarithm of the commutator, all nested brackets are
mixed, and their coefficients in b are divisible by four.
For degree two the coefficient is ±4. For degrees m ≥ 3
other than four, the previous estimate m−1−v₂(m) ≥ 2
gives the claim. In degree four, expand the associative
logarithm of exp(X)exp(Y)exp(−X)exp(−Y). The logarithm
argument minus one starts in degree two, so the log
correction in degree four has only a denominator 2.
In the product of exponentials, mixed words in degree
four have factorial denominators with valuation at most
two: the largest possibilities come from partitions
3+1 and 2+2. The Dynkin–Specht–Wever map costs another
two powers of two, and the factor 4³ leaves at least two
powers of two in every coefficient. Since each mixed
bracket is killed by 2^h, the resulting log is killed
by 2^max(h−2,0). Powers in BCH coordinates are additive
multiples, giving the group order bound.

For an exact quartic counterexample to this restriction
on squares, let a ≥ 3 and A = (ℤ/2^(a+2)ℤ)². Let t of
order 2^a act on A by T = diag(5,5⁻¹). The valuation of
5^(2^r)−1 is r+2, by repeated squaring, so this action
has the stated order. The semidirect product P is
powerful since (T−1)A ⊆ 4A ⊆ P⁴. Put
J(u,v) = (−v,u) and define α(v,t^j) = (Jv,t^(−j)).
The relation JTJ⁻¹ = T⁻¹ makes α an automorphism,
and J² = −1 gives exact order four. The four factors
in the splitting norm have exponents j, −j, j, −j
on t and their vector sum after multiplication is

    v + T^j Jv − v − T^j Jv = 0.

In P² take X = t² and Y = 2e₁. The order of X is 2^(a−1)
while [X,Y] has order 2^(a−2), since 5²−1 has valuation
three. This violates the two-power drop required by a
BCH presentation for 4b. Thus even the square subgroup
of a full quartic powerful section need not have such
a presentation. At power depth s the same inputs give
a drop of s where the commutator is nontrivial, so this
family does not disprove the criterion at depth two.

### The semidirect examples acquire a presentation at depth two

For the semidirect example above and 0 ≤ s < a, write
P_s = P^(2^s). Its base is 2^s A and its cyclic factor is
⟨t^(2^s)⟩. Indeed the 2^s-th power of (v,t^j) has base
coordinate (1+T^j+⋯+T^((2^s−1)j))v, divisible by 2^s.
To see the divisibility on either diagonal entry q,
factor the scalar sum as the product of 1+q^(2^r) for
0 ≤ r < s. Each factor is even since q is odd. Powers of
the base and cyclic elements separately supply both
factors of P_s.

In coordinates scaled by 2^s, lift P_s to the semidirect
product of ℤ₂² and ℤ₂ in which u acts by
diag(5^(2^s u),5^(−2^s u)). Its Lie lattice L_s has
bracket determined by the abelian base and

    [u,v] = u B_s v,     B_s = 2^s log(5) diag(1,−1),

where u denotes a cyclic coordinate and v a base vector.
For example embed in affine block matrices. In the
matrix exponential the vector coordinate is multiplied by
Σ_(r≥0) (uB_s)^r/(r+1)!, an integral matrix congruent
to the identity modulo two. Hence exponential preserves
the base congruence lattices for each cyclic coordinate.
The automorphism (v,u) ↦ (Jv,−u) lifts and preserves the
bracket by JB_sJ⁻¹ = −B_s. The kernel defining P_s has
logarithmic lattice

    M_s = 2^(a+2−s)ℤ₂² ⊕ 2^(a−s)ℤ₂.

For the bracket b = [ , ]/4 on L_s, the only additional
ideal check is the action of a cyclic kernel element on
an unrestricted base vector. Its base value is divisible
by 2^a, since v₂(log(5)) = 2. This lies in the base
kernel precisely when s ≥ 2. The base kernel itself is
stable under all cyclic coordinates. Thus for s ≥ 2
the quotient of L_s by M_s carries b and P_s has the
BCH law for 4b, with its given quartic action preserving
b. For s ≥ a the subgroup is abelian, since the cyclic
factor has disappeared.

At s = 1 the earlier commutator-order obstruction rules
out every presentation of the required form. At s = 0
the same generators t and e₁ give a commutator of order
2^a, equal to the order of t, so the obstruction also
applies. This family therefore has a sharp threshold
at s = 2. The calculation identifies the relevant
condition on the lift: the logarithmic kernel must
absorb brackets divided by four, including those from
cyclic relations whose exponent is smaller than the
base exponent.

### Fourth-power presentations for commuting actions

Let P = A ⋊ H with A and H finite abelian 2-groups. Write T_h
for the action of h on A, and suppose T_h = 1+4B_h for some
B_h in End(A), for every h. The factorization is an assumption
in the endomorphism ring, which can be stronger than containment
of the image of T_h−1 in 4A when A has mixed exponents.
Then P⁴ = 4A ⋊ H⁴: the four-term scalar norm for each T_h is
divisible by four in End(A), and fourth powers of elements of the
two factors generate 4A and H⁴ separately.

Define on A the endomorphism

    ℓ_h = Σ_(m≥1) (−1)^(m+1) (4^m/m) B_h^m.

The coefficients are integral and tend to zero 2-adically.
Each is divisible by four, so changing B_h by an endomorphism
annihilated by 4 changes no term. The one-variable formal
identities give ℓ_(h⁴) = 4ℓ_h and exp(4ℓ_h) = T_h⁴,
with the series evaluated after absorbing denominators in
the powers of four.

On 4A the map h ↦ ℓ_h is additive. Indeed the formal
difference of log((1+4B)(1+4C)) and the sum of the two logs
vanishes on making B,C commute. Its homogeneous part of
degree m ≥ 2 has coefficients divisible by 2^(m+1):
expanding the logarithm loses at most m−1 powers of two
from the factor 4^m. The integer kernel of the map to
commuting polynomials is generated by BC−CB, as seen by
sorting words by adjacent swaps. Since T_h and T_k commute,
16(B_h B_k−B_k B_h)=0, so every difference term kills 4A.
Also the ℓ_h commute with each other: the coefficients
in products of two such log series are divisible by 16,
and moving powers past one another introduces the same
commutator ideal. If h⁴=1 then 4ℓ_h=0 on A, and ℓ_h
kills 4A. Hence d(h⁴)=ℓ_h restricted to 4A defines an
additive map from H⁴ to commuting endomorphisms of 4A.

On the additive group 4A ⊕ H⁴ use the semidirect Lie
bracket b defined by d. Its BCH law for 4b gives P⁴.
In fact the exponential in the semidirect coordinates
sends (v,q) to (F(4d(q))v,q), where
F(Z)=Σ_(m≥0) Z^m/(m+1)!. This identity follows by the
affine block matrix exponential in formal variables.
The coefficients evaluate integrally since d(q) is
divisible by four in End(4A). The matrix factor is the
identity modulo two and is invertible, and the conjugation
action is exp(4d(q))=T_q. Thus the exponential formula
is an isomorphism with the specified semidirect product.

The construction is natural for automorphisms preserving
both factors, since the finite logarithm is independent of
the chosen B_h and commutes with conjugation by automorphisms
of A. In particular any quartic splitting action preserving
the factors acts on this presentation with its original
order. The derivation is available even for mixed base
exponents and commuting operators that cannot a priori be
lifted to a common torsion-free diagonal action.

### Mixed exponents obstruct the presentation at every prescribed depth

Fix s ≥ 0, put m = 2^s, and choose b > s. Let A₀ be the
direct sum with generators e_j of order 2^(b+2j), for
0 ≤ j ≤ m. Define an endomorphism F by e_j ↦ 4e_(j+1)
for j < m and e_m ↦ 0. This respects the orders and
F(A₀) ⊆ 4A₀. It is nilpotent, so S = 1+F is an
automorphism. Its order is a power of two: its cyclic
group lies in 1 plus the nilpotent ring of polynomials
in F with zero constant term, whose additive group
has 2-power order.

On A = A₀ ⊕ A₀ let T = diag(S,S⁻¹), and define
P = A ⋊ ⟨t⟩ with t acting by T and having the same
order as T. Each of S−1 and S⁻¹−1 maps A₀ into 4A₀.
Therefore P′ = (T−1)A ⊆ 4A ⊆ P⁴, so P is powerful.
The quarter-turn J(u,v) = (−v,u) satisfies JTJ⁻¹ = T⁻¹.
As in the scalar example, α(v,t^j) = (Jv,t⁻ʲ) has
exact order four and has trivial full norm: the four
base terms in the product are v, T^jJv, −v, −T^jJv.

In P^(2^s), take x = 2^s e₀ from the first copy and
y = t^(2^s). The displacement (S^m−1)x has e_m
coordinate 2^(s+2m), since the top binomial term is
F^m and all lower terms land in earlier summands.
That coordinate has order 2^(b−s), the exact order
of x. Thus the group commutator with x has the
same order as x. This violates the two-power drop
required by any BCH presentation for 4b₀ with a
finite Lie bracket b₀, irrespective of how the
presentation represents the action.

Consequently image containment (T−1)A ⊆ 4A cannot
replace endomorphism divisibility, even by taking
powers to any fixed additional depth. By constructing
the chain for depth s+2, we also rule out a uniform
lift with a Lie ideal kernel for the subgroup at
depth s in that example. Such a lift would give the
prohibited presentation at depth s+2 by the converse
above. All these examples are metabelian. They rule
out this route to a universal derived-length bound,
while leaving the bound itself possible.

### A direct constraint on actions on abelian normal sections

Let A be an abelian α-invariant normal subgroup of a full
quartic splitting group P. Write J for the restriction of α
to A and T_g for conjugation by g on A. In the semidirect
extension implementing α by a, the elements ga and vga
both have fourth power one for every v ∈ A. Collecting
the four copies of v to the left gives the endomorphism
identity

    1 + T_g J + (T_g J)² + (T_g J)³ = 0

on A for every g. The same calculation works on invariant
abelian normal sections of a quotient.

Suppose J² acts as inversion on A. Let B be the subgroup
of elements of P whose action on A commutes with J. For
g ∈ B write T = T_g. The norm on ga gives

    (1−T²)(1+TJ) = 0.

The norm on g⁻¹a, after multiplying by −T³, gives
(1−T²)(T+J) = 0. Multiplying the first relation by J
and adding the second gives 2J(1−T²)=0. Thus g²
centralizes 2A for every g in B. In particular

    [2A,B²] = 1,      [A,B²] has exponent dividing two.

Here B² is generated by the squares, and the second
statement follows because each such action is the identity
on 2A. The action of B on 2A factors through the
elementary abelian quotient B/B². This requires neither
a split extension by B nor divisibility in End(A).
If the action on A commutes with J for all of P, then
2A is central in the subgroup generated by 2A and P².
The general case still needs control on the conjugation
operators that fail to commute with J. The mixed-exponent
shift examples above have precisely that feature.

### The action on a power of the abelian section is abelian

Keep J² = −1 on A and let θ(T) = JTJ⁻¹ on the image
of P acting on A. This is an automorphism of that image
because A is α-invariant. For each conjugation operator T,
the norm shows (TJ)⁴=1, and

    (TJ)² = −T θ(T).

In particular U = T θ(T) satisfies U²=1, even when T
and J do not commute.

First suppose every T belongs to 1+4End(A). Then U=1+4B
for some endomorphism B and U²=1 gives 8B(1+2B)=0.
The factor 1+2B is invertible, since 2B is nilpotent on
a finite abelian 2-group. Thus 2(U−1)=0. On 2A the
automorphism θ of the induced image therefore sends every
T to T⁻¹. Since inversion is an automorphism only on an
abelian group, the image of P on 2A is abelian. Equivalently,
P′ centralizes 2A. No splitting of the extension by A or
commutation between T and J is required.

### Uniform displacement using only image containment

The exponent-dependent estimate can be replaced by a bound
independent of A. If U²=1 and F = U−1 maps A into 4A,
then for B = F(A) we have

    2B = F²(A) ⊆ F(4A) = 4B.

Thus 2B = 4B. Since B is a finite abelian 2-group,
iteration gives 2B=0. This proves that U centralizes 2A
without dividing F by four in End(A).

The action conclusion also holds under a weaker hypothesis on J.
It suffices that J² centralize the conjugation image of P on A.
Indeed θ² then acts trivially on that image, and with
U = Tθ(T) one has (TJ)² = UJ² and (TJ)⁴ = U².
The full quartic norm gives U²=1. If all conjugations
satisfy (T−1)A ⊆ 4A, their θ-images do too, and hence
(U−1)A ⊆ 4A. The displacement bound above shows that
θ acts by inversion on the image on 2A, which must be
abelian. Equivalently [A,P′] has exponent dividing two.
In particular this applies to a powerfully embedded
abelian normal subgroup A, meaning [A,P] ≤ 4A here,
whenever the square of the splitting action commutes
with the induced action. The case where it does not
commute remains outside this argument.

### The displacement bound fails when the squared action moves the operators

Let R = ℤ/2^nℤ with n ≥ 3, A = R ⊕ R², and H = R²
additively. For h ∈ H let T_h(x,v) = (x,v+4hx).
These shears give a powerful group P = A ⋊ H since
[A,H] ⊆ 4A. Let C be the quarter-turn of R² and set
J(x,v) = (−x,Cv). Conjugation by J sends T_h to T_(−Ch),
so there is an automorphism α of P acting by J on A
and −C on H. It has exact order four.

The norm of (0,h) is trivial since 1−C+C²−C³ = 0 on H.
For (w,h) the additional base component of the norm is
(1+S+S²+S³)w with S = T_h J. The operator 1+S maps A
into the R² summand because S acts by −1 on A/R².
On the R² summand S acts by C, whose square is −1.
Thus (1+S²)(1+S)=0 and the full splitting identity
holds on P.

But θ(T_h)=T_(−Ch) and T_h θ(T_h)=T_(h−Ch). Taking
h to be a basis vector, this shear has displacement
of order 2^(n−2) on (1,0). Its displacement remains
unbounded on every prescribed fixed power subgroup of
A. Here J² acts as +1 on the first summand and −1 on
the second. It sends T_h to T_(−h) by conjugation and
does not centralize the conjugation image. Thus even
divisibility by four in End(A) does not give a
uniform bound on the same operator Tθ(T) after the
centralizing hypothesis is removed. The conjugation
image itself is abelian in this example. The large
displacements occur between the two summands with
different signs for J², suggesting control by a
filtration of the module rather than by their orders.

### From bounded module filtrations to bounded derived action

Let A be powerfully embedded and abelian in a full quartic
splitting section P, so [A,P] ⊆ 4A. Suppose A has a filtration
0 = A₀ ≤ A₁ ≤ ⋯ ≤ A_l = A invariant under P and J, with
J² centralizing the action on each factor A_i/A_(i−1).
For a mixed-depth filtration also require
[A_i,P] ⊆ 4A_i + A_(i−1) on each factor. This last condition
is automatic if the layers are split as additive groups at
each step and the induced conjugation acts trivially modulo
the fourth multiples on each layer. Containment in 4A
alone does not imply it on arbitrary subquotients.

The preceding displacement theorem on each factor gives
2(T−1)A_i ⊆ A_(i−1) for every conjugation T induced by P′.
Let E be the ring of endomorphisms preserving the filtration
and let D be its ideal of endomorphisms lowering it by one.
Then D^l=0 and 2(T−1) ∈ D. Write K for the image of P′ in E.
For V in the r-th lower central subgroup of K, induction gives

    2^r(V−1) ∈ D^r.

For the commutator step, the difference between UV and VU
is [(U−1),(V−1)] in the associative ring. Thus the
displacement of their group commutator is that difference
times invertible operators in E, up to sign and the
commutator convention. With U in K and V in the r-th
lower central subgroup, multiplication by 2^(r+1) puts
this in D^(r+1). The divisibility condition is preserved
by products, inverses and conjugation in K, so it holds
on the subgroup generated by these commutators.

Taking r=l, the l-th lower central subgroup of K acts
trivially on 2^l A. Consequently the image of P′ on 2^l A
is nilpotent of class at most l−1. For example, when a
two-factor invariant filtration satisfies the hypotheses,
P′ has abelian image on 4A and the image of P on 4A
is metabelian. This turns the search for bounded module
action into a precise filtration question. For the
unrestricted case, both the length and the factorwise
powerful embedding condition still require proof.

### The ideal generated by commutators with the squared action

Suppose now that each conjugation T on A has T−1 in
4End(A). Choose an endomorphism B_T with T−1=4B_T and
let E be the unital subring generated by J, the conjugations
T, and the chosen B_T. Let I be the two-sided ideal in E
generated by J²T−TJ² for all T. Every factor of the
filtration by I^r A has J² centralizing the action, and
conjugation displacements are contained in four times
that factor because B_T preserves I^r A. One may use
E = End(A), but this can make I much larger. In the
two-block shear example, choosing the natural off-diagonal
divisions makes I²=0 in the smaller E. In the full matrix
ring the same generators include an elementary matrix
times eight, whose two-sided ideal contains eight times
every matrix unit. Powers of that ideal have unbounded
exponent as n grows for every fixed positive power.
Each generator of I lies in 4E, so I^r ⊆ 4^r E.
This ensures that the filtration terminates, although
this observation only bounds its length in terms of
the exponent of A.

One can also work in the ring E/I to obtain a criterion
that uses annihilation by a bounded power of two in place
of literal termination. The images of J² and T commute
there. As before U = T(JTJ⁻¹) has U²=1 in that ring and
U=1+4B for some B. Since 1+2B remains invertible,
2(U−1)=0 in E/I. Now reduce further on the ideal 2(E/I).
Conjugation by J induces inversion on the image of the
operator group acting by left multiplication on that ideal:
the images of T and (JTJ⁻¹)⁻¹ agree there. That image is
abelian. Evaluating the resulting trivial derived action
at 2 times the identity of E/I gives

    2(T−1) ∈ I  for every T induced by P′.

The group-commutator induction then gives
2^r(T−1) ∈ I^r for every T induced by γ_r(P′).
Consequently, if 2^d I^r = 0 for uniform d,r, then
the r-th lower central subgroup of P′ acts trivially
on 2^(r+d)A. The task is now to bound a power of this
ideal modulo bounded torsion. This formulation retains
the actual congruence relations among operators, even
when some factors of the canonical filtration are
not direct summands as additive groups.

### A uniform bound from central odd operator components

Let E be the action ring above. Assume it has the form
generated by J and a J-stable coefficient ring R containing
the conjugation operators T and the selected B_T.
Extend scalars to S = ℤ₂[i]. For T in the conjugation
image put

    F_j(T) = Σ_(r=0)^3 i^(−jr) J^r T J^(−r).

Assume that the two odd components F₁(T), F₃(T) commute
with all of R_S. This holds, for example, if the chosen
coefficient ring is commutative. No commutation is needed
between the even components themselves.

On A_S an operator F_j(T) sends the J-eigenspace with
index k into the eigenspace with index k+j. A composition
of three operators of the same odd degree passes through
the zero eigenspace on every homogeneous input, counting
the initial and final spaces. That zero space is killed
by four because the norm of J vanishes. Hence four times
the composition vanishes on the sum of the eigenspaces
and sixteen times it vanishes on A_S, since the Fourier
formula puts 4A_S in that sum.

For each generator of I, twice that generator equals,
up to sign, (F₁(T)+F₃(T))J². After expanding a product
of five generators with arbitrary intervening elements of
E, move powers of J to the right by conjugation and
move odd components past coefficients in R_S by the
centrality hypothesis. Each term contains three odd
components of the same degree, since there are five
odd components and only two degrees. It is killed by
sixteen. Thus 2^9 I^5 = 0. The operator ideal criterion
makes γ₅(P′) act trivially on 2^14 A. This is a uniform
bound for an action with central odd components, even
if the remaining operators do not commute. The next
obstacle is controlling products when even coefficients
can prevent reordering of the odd components.

### Elementary shears of noncommuting degrees

There is a direct bound when the conjugation image on A is
generated by individual elementary shears in an ordered
decomposition

    A = A₁ ⊕ ⋯ ⊕ A_k

over a finite `ℤ₂[i]`-module. Assume J is scalar on each
block, with scalar λ_j in {−1,i,−i}, and every generator
has the form 1+F for a single block map F from A_j to A_i
with i < j. The block maps need not commute, and there is
no bound on k. Write p(z)=1+z+z²+z³.

If a shear 1+F in the conjugation image joins blocks of
the same scalar λ, then the norm p((1+F)J)=0 gives
λ p′(λ)F=0. Indeed the only off-diagonal contribution
in the polynomial is linear in F, since F²=0 and F
commutes with J on those blocks. Differentiating
(z−1)p(z)=z⁴−1 and evaluating at λ gives
(λ−1)λ p′(λ)=4. Thus 4F=0 for every such shear.

Now take a nonzero product of three generating block
maps. It connects a descending path through four
blocks. Two of the four blocks have the same scalar.
The map given by that consecutive subpath appears as
the off-diagonal entry of a shear in the conjugation
image: for composable maps F and G along a descending
path, the commutator of 1+F and 1+G is 1+FG or its
inverse, depending on convention. Repeat along the
subpath. The same-scalar rule therefore kills its map
after multiplication by four, and so kills the whole
three-edge product. The conclusion also holds for
products that are zero because they do not compose.

Let N be the nonunital associative ring generated by
the generating block maps. We have 4N³=0, since every
word of length at least three has a three-edge segment.
The group generated by the shears is contained in 1+N,
and its third lower central subgroup in 1+N³. Therefore
the conjugation image on 4A has nilpotency class at most
two. This bound allows noncommuting coefficient maps and
arbitrary numbers of blocks. With displacements that
are sums of independent block maps, the subpath shear
need not belong to the image. Extracting it, or finding
a replacement for the same-scalar calculation, is the
remaining issue for this argument.

## A near-full gap on nilpotent section cosets

Let P be a finite group and let f:P→N be a product of
homomorphisms, their pointwise inverses, and constants
into a nilpotent group N of class at most c. Then for
each value b, either f is constantly b or the b-fibre
has density at most 1−2^(−c). Use the lower central
filtration N₀=N₁=N and N_j=γ_j(N) for j ≥ 1.
Each homomorphism has all second differences trivial,
so is polynomial for this filtration, as is each constant.
The Lazard–Leibman product and inverse theorem gives
filtered degree at most c for f, independent of the
number of factors.
[Lazard–Leibman theorem, Proposition 6.2](https://annals.math.princeton.edu/wp-content/uploads/annals-v175-n2-p02-p.pdf#page=28)

Here is the density argument. For a polynomial of degree
at most d, translate by a constant so that the target
value is one. If its exceptional set has density less
than 2^(−d), then for every h the first difference
f(x)⁻¹ f(xh) has exceptional density less than
2·2^(−d) = 2^(−(d−1)), by the union bound. All those
differences have degree at most d−1, so induction gives
that each is constantly one. Hence f is constant.
Degree zero is immediate. The gap cannot be improved
for this general class of maps: on the domain C₂^c
take the iterated left-normed commutator of the c
homomorphisms x ↦ 1+x_j E_(j,j+1) into the unitriangular
group over 𝔽₂, using a single map for c=1. The value is
1+(∏ x_j)E_(1,c+1), nontrivial at exactly one point.

In particular, on a coset of a normal nilpotent section
of class c, collecting an arbitrary word with fixed
coefficients expresses each term in the section as
a conjugated variable or inverse. If the fibre is
nonempty on the coset, normalize by one solution so
all the values lie in the section. The gap forces any
fibre of density above 1−2^(−c) to be the whole coset.
This also holds for independently twisted quartics
whose automorphisms preserve the section. The threshold
depends on class, so it does not yet convert arbitrary
near-full quartic cosets into full cosets uniformly.

### Fixed operators and equal-scalar blocks at successive depths

There is a direct power-displacement identity for an
automorphism U of a finite abelian 2-group A with
(U−1)A ⊆ 4A. Put F=U−1 and B=F(A). Then
F(B)=F²(A) ⊆ 4B. The displacement image of U² is
C=(2+F)(B). It is contained in 2B, and
2B ⊆ C+4B by the same formula. Since 4B=2(2B),
the finite quotient 2B/C equals twice itself and is
therefore zero. Thus (U²−1)A=2(U−1)A exactly.
Applying the same argument to each power gives

    (U^(2^k)−1)A = 2^k(U−1)A.

For a full quartic action on A let T be an induced
conjugation with (T−1)A ⊆ 4A. If T commutes with J on
a characteristic power subgroup A* of A, then on A*
the norm gives T⁴=1. The image containment persists
on A*, so the identity shows that T is trivial on 4A*.
This bounds the displacement of fixed operators without
requiring a lift or divisibility in End(A).

There is also a leading-block version without any
commutation assumption. Let D be the two-sided ideal
generated by all conjugation displacements in the
operator ring generated by J and the conjugations.
If X=T−1 belongs to D^r, expand (TJ)⁴=1 to obtain

    X + JXJ⁻¹ + J²XJ⁻² + J³XJ⁻³ ∈ D^(2r).

All omitted terms have at least two factors from D^r.
When J has a scalar block decomposition, the same-scalar
block of the left side is four times the corresponding
block of X. Thus the same-scalar block of a general
displacement is controlled modulo the doubled ideal
depth, without needing that block to be an individual
shear. This does not yet isolate the higher-degree
mixed products needed to pass from the leading-block
condition to bounded nilpotent action.

### Second differences control opposite-degree products

Let θ be conjugation by J in the operator ring, and let D
be the ideal generated by conjugation displacements. For
X=T−1 and Y=V−1 in D^r, compare the norm of TV with the
norms of T and V. Since TV−1=X+Y+XY, the terms of
degree at most two give the bilinear relation

    Σ_j θ^j(XY)
      + Σ_(j<k) [θ^j(X)θ^k(Y) + θ^j(Y)θ^k(X)]
      ∈ D^(3r),

where the indices range from 0 to 3. Thus the same
relation holds over ℤ₂[i] on the linear span of those
displacements. This span is θ-invariant, so the Fourier
components of the displacements belong to it.

Take homogeneous X and Y in this span, of respective
eigenvalues q and q⁻¹ under θ, where q is a nonidentity
fourth root of unity. By the geometric-sum identity,

    (1−q) Σ_(j<k) q^j q^(−k) = −4,
    (1−q) Σ_(j<k) q^(−j) q^k = 4q.

Multiplying the bilinear relation by 1−q then gives
4q(YX−XY) ∈ D^(3r), or 4[X,Y] ∈ D^(3r) for the
associative commutator. This uses the full quartic norm
and needs no individual block shears.

For degrees 1 and 3 there is a further consequence on A.
Write X for degree 1 and Y for degree 3. Modulo D^(5r),
four times (XY)² agrees with four times each of
(YX)² and X²Y², by moving factors using the relation above.
On an eigenspace of J of grade 1 use (XY)², whose first
applied Y goes through grade zero. On grade 3 use (YX)²
and on grade 2 use X²Y², where the second applied Y
reaches grade zero. The grade-zero eigenspace itself
is killed by four by the norm of J. Multiplying by
another four therefore sends the result into D^(5r)A_S
on each eigenspace. Since four times A_S lies in their
sum, it follows that

    64 (XY)²(A_S) ⊆ D^(5r) A_S.

This is a depth gain for an alternating pair of noncommuting
odd components. A corresponding estimate for products of
different opposite-degree pairs, with even coefficients
interposed, is still needed for a bound on the whole ideal.

### Three distinct odd components and one intervening even component

Write W_r for the scalar span of displacements T−1 in
D^r, after extending scalars to ℤ₂[i]. For X ∈ W_r and
Y ∈ W_s of opposite degrees, the preceding polarization
gives the mixed-depth estimate

    4[X,Y] ∈ D^(r+s+min(r,s)).

In fact the exact difference of the norms for TV, T and V
cancels every term involving X alone or Y alone. All mixed
terms beyond the displayed quadratic part have at least
three entries, including at least one of each. This proves
the estimate at unequal depths as well.

Consider a product of three odd homogeneous operators in
W_(r₁), W_(r₂), W_(r₃), and put w = r₁+r₂+r₃ and
m = min(r₁,r₂,r₃). After multiplication by four we may
swap any adjacent opposite degrees modulo D^(w+m).
No factor accumulates from using several swaps, since
each swap compares two words with the same factor four.
If the three degrees are all equal, their applications
pass through grade zero on every homogeneous input.
Otherwise, on inputs of grade 1 put a degree-3 operator
first in the order of application, and on grade 3 put a
degree-1 operator first. On grade 2 put the two operators
of the repeated degree first. Each ordering passes through
grade zero. The order within each degree is preserved,
so all the reorderings use only the permitted swaps.
One more factor four kills the intermediate grade zero,
and the Fourier formula supplies a final factor four
for arbitrary inputs. Thus for every such triple,

    64 X₁X₂X₃(A_S) ⊆ D^(w+m) A_S.

The estimate extends to one interposed even homogeneous
operator E₀ ∈ W_s, with total depth w+s and gain
min(m,s), after replacing 64 by 256. To see this, move E₀
to the right via the associative commutator identity.
Each correction term replaces E₀ and one odd factor by
their commutator, still of odd degree. For homogeneous
U ∈ W_u and V ∈ W_v, the associative commutator is,
modulo D^(u+v+min(u,v)), a linear combination of group
commutator displacements in W_(u+v). This is because
[T−1,S−1] is the leading displacement of a group
commutator, up to convention. Applying the Fourier
projector without dividing by four shows that four times
[U,V] has a homogeneous representative in W_(u+v)
modulo that error. After one common factor four the
correction terms are therefore triples to which the
odd estimate applies, and the reordered term is an
odd triple followed by E₀. The remaining issue is to
control arbitrary products in the action ideal without
a scalar loss that grows with the number of interposed
factors.

### Arbitrary intervening coefficients from the unscaled action ring

There is no loss depending on the number of intervening
coefficients if they come from the group action at the
relevant depth. Let K be the conjugation image, let
K_r = {T ∈ K : T−1 ∈ D^r}, and let E_r be the unital
operator ring generated by K_r and J, with no endomorphism
divisions adjoined. Let I_r be its two-sided ideal generated
by J²T−TJ² for T ∈ K_r. Then

    512 I_r³ A ⊆ D^(4r) A.

Indeed J normalizes K_r and J⁴=1, so E_r is linearly
spanned by T J^j for T ∈ K_r and 0 ≤ j < 4. In a product
with three generators of I_r, every intervening T
can be replaced by 1 modulo D^(4r), since the three
generators already contribute D^(3r). Move the remaining
J powers to the right by conjugation. This keeps each
commutator a generator of the same form. Twice each
generator is, up to sign, the sum of its two odd Fourier
components times J². Thus eight times the product becomes
a sum of odd triples followed by powers of J. The odd
triple estimate kills the leading product after another
factor 64, yielding the asserted inclusion. Scalar
extension and restriction give it on A itself.

An endomorphism divided by four need not belong to E_r
or be a scalar operator modulo D^r. Also the output
inclusion uses D rather than I_r. Therefore this does
not by itself iterate to a fixed annihilating power
of the larger ideal containing the chosen divisions.
It removes the intervening-coefficient loss for the
unscaled action at every depth.

### Bounded-order congruence operators and squared centralizers

Let H be any group of operators on A with (T−1)A ⊆ 4A
for all T in H. By the exact power-displacement identity,
the set Ω_i(H) of operators of order dividing 2^i is
exactly the kernel of restriction to 2^i A. In particular
this set is a subgroup. For i≥1 it is nilpotent of class
at most ⌈i/2⌉, uniformly in the exponent and rank of A.

Indeed each displacement F of an operator in Ω_i(H) has
image killed by 2^i, and also maps A into 4A. A product
F₁⋯F_r maps A into 4^(r−1)F₁(A), since the inner maps
each contribute a factor four. It is zero for
r ≥ ⌈i/2⌉+1. If B is the nonunital associative ring
generated by these displacements, then B^r=0 for that r,
and Ω_i(H) is a subgroup of 1+B. The usual multiplication
of displacements puts its r-th lower central subgroup in
1+B^r. In particular Ω₁(H) and Ω₂(H) are abelian even
with unequal base exponents.

Now let θ be a full quartic splitting action on H induced
by J. In the centralizer C of θ² in H the restriction of
θ is involutory. Consequently (Tθ(T))²=1 on C, so θ acts
as inversion on C/(C∩Ω₁(H)), making this quotient abelian.
Thus C is metabelian and its derived subgroup acts
trivially on 2A. Applying the same argument to the image
H_j on 2^j A gives a restriction from H_j to H_(j+1) that
sends the centralizer of the induced θ² to an abelian image.
This formulation includes operators that first become
fixed after passage to 2^j A. It still leaves the problem
of deriving a bound on all of H_j from the behavior of
these centralizers and bounded-order kernels.

### A torsion-free reduction for the congruence action bound

Consider any sequence H_n of finite quartic splitting
congruence images of the kind above. Let H* be their
direct product and B the subgroup of tuples whose
coordinate orders are bounded by a single power of two
depending on the tuple. This is a characteristic
subgroup: its elements are precisely the torsion elements
in H*, and the subgroup property follows from the
coordinate groups Ω_i(H_n). The full splitting action
descends to H*/B. The quotient is torsion-free, since
if a power of a tuple has bounded coordinate orders,
so does the tuple itself. In particular its induced
quartic automorphism has no nonidentity fixed point:
a fixed point would satisfy x⁴=1 by the norm.

If every such torsion-free quotient is soluble, then the
finite groups H_n in this class have absolutely bounded
derived length. Otherwise take a sequence of unbounded
derived length increasing to infinity. For every fixed
k and b, sufficiently late groups in this sequence have
some value of the balanced derived word δ_k of order
greater than 2^b. Indeed, if all its values belong to
Ω_b(H_n), then they generate H_n^(k) inside that
characteristic subgroup, which has class at most ⌈b/2⌉.
This would bound the derived length of H_n in terms of
k,b. For a fixed k, choose a tuple of word inputs whose
coordinate values have unbounded orders. Its δ_k value
survives in H*/B. Thus H*/B is nonsoluble if the proposed
finite bound fails. The converse follows by taking
products and quotients of groups of uniformly bounded
derived length.

A sufficient structural property of H*/B would be
residual torsion-free nilpotency. In that case, for any
nonidentity element, start with a torsion-free nilpotent
quotient detecting it and intersect the kernels over the
four automorphism translates. The resulting equivariant
quotient is still torsion-free nilpotent, since it is a
subgroup of a finite product of those quotients. The
norm again makes the induced automorphism fixed-point-free.
If its order is four, Kovács's theorem gives a central
second derived subgroup, and hence derived length at
most three. If its order divides two, the norm and
torsion-freeness force inversion, giving an abelian
quotient. Residual detection would therefore give
derived length at most three in H*/B itself.
[Kovács, Groups with regular automorphisms of order four](https://archives.maths.anu.edu.au/people/Kovacs/K004.pdf)

The missing step is residual torsion-free nilpotency or
another reason for solubility of this torsion-free quotient.
Coordinate nilpotency alone does not establish that
residual property after killing all bounded-order tuples.

### A faithful characteristic-zero module for the torsion-free quotient

For the product H* and its bounded-order subgroup B, put
V = ℚ ⊗ (∏ A_n). The product action has kernel exactly B.
An element of B has displacement images of uniformly
bounded order by the power-displacement identity, so acts
trivially after tensoring. Conversely, if the coordinate
operator orders are unbounded, choose in each coordinate
a vector for which the displacement has the full exponent
of that displacement image. These exponents equal the
operator orders, again by the power-displacement identity.
The tuple of displacements then has infinite order, so its
class in V is nonzero. Thus H*/B acts faithfully on V.

The coordinate operators J give an operator J on V with
J⁴=1. The stronger norm relation 1+TJ+(TJ)²+(TJ)³=0
survives for every T in H*/B, since it holds on each
coordinate module. Over ℚ(i) this means each TJ is
semisimple with eigenvalues among −1,i,−i, even
when V has infinite dimension. In particular J itself has
no fixed vectors. This representation preserves more than
the abstract fixed-point-free automorphism of H*/B.

For a finite-dimensional subquotient invariant under H*/B
and J, let G be the Zariski closure of the image of H*/B
over an algebraic closure of ℚ. The quartic identity holds
on G as it is polynomial. Differentiating the group norm
at the identity gives θ-norm zero on Lie(G), where θ is
conjugation by J. Thus the Lie algebra has a ℤ/4 grading
with zero grade zero and has absolutely bounded derived
length by Kreknin. The same bound holds on G⁰ because
in characteristic zero the connected derived groups have
the corresponding derived Lie algebras.
[Borel, Linear Algebraic Groups, commutators and Lie algebras](https://www.math.utah.edu/~ptrapa/math-library/borel/%20Borel-Linear-Algebraic-Groups-1991.pdf#page=82)

If such subquotients with connected closure separate the
operators, their common derived-length bound transfers to
H*/B. In particular the closure is connected on any
finite-dimensional subquotient where every image element
is unipotent: the powers of a unipotent element are
Zariski-dense in its one-parameter subgroup, by the
polynomial exponential of its nilpotent logarithm.
The general product module does not yet supply a
separating family of subquotients with these properties.

### Finite-dimensional subquotients need not separate the product action

Take R_n = ℤ/2^nℤ and A_n = R_n² for n ≥ 3. Let H_n
consist of the diagonal operators T(u)=diag(u,u⁻¹) for
u ∈ 1+4R_n. Let J be the quarter-turn. Then J conjugates
T(u) to its inverse, and (T(u)J)²=−1, so the full
quartic operator norm holds. All these actions are abelian
congruence actions. Put C = ℚ ⊗ (∏ R_n), so the
characteristic-zero product module is C².

The rational group algebra of the product action contains
every scalar multiplication by an element of C. First
the constant tuple T(5) gives the projection P onto the
first coordinate by interpolation between 5 and 1/5.
For any tuple u in ∏(1+4R_n), the operator

    T(u)P + T(u)⁻¹(1−P)

is scalar multiplication by u. Subtracting the identity
from the scalar operator for u=1+4a and dividing by 4
gives scalar multiplication by any a in ∏R_n, and
rational linear combinations give all of C.

Let x in C be represented by x_n=2^⌈n/2⌉. It is
nonzero because its additive coordinate orders are
unbounded. For every m≥1, it is a product of m
nilpotent elements of C. In coordinate n, split the
exponent ⌈n/2⌉ into m integer summands as evenly as
possible, and take the corresponding powers of two.
Each factor is nilpotent in C: some fixed power
depending on m kills all sufficiently late coordinates,
and finitely many remaining coordinates vanish under
rationalization. Hence x lies in every power of the
nilradical of C.

On a finite-dimensional invariant subquotient of C²,
even after scalar extension to any characteristic-zero
field, the scalar operators from C act through a
finite-dimensional commutative algebra over that field.
Its nilradical is nilpotent. Therefore the scalar x
acts as zero on every such subquotient. The operator
T(1+x) is nontrivial on C² but acts trivially on every
finite-dimensional invariant subquotient: its displacement
is scalar x times the diagonal operator with entries
1 and −(1+x)⁻¹, also in the group algebra.

Thus finite-dimensional subquotients of this particular
module cannot be expected to separate the operator
group, even with arbitrary fields of coefficients.
This obstruction concerns the module obtained by
rationalizing the product. It does not exclude other
representations of the quotient group, which in this
example is abelian.

### The subgroup generated by unipotent operators has bounded derived length

Let H act faithfully on a vector space of arbitrary dimension
over a characteristic-zero field, with θ induced by J and
with the full quartic splitting identity on H. Call T
unipotent if T−1 is nilpotent as an operator, with some
finite index depending on T. The subgroup generated by
the unipotent elements of H has absolutely bounded derived
length. This argument needs only the splitting identity
and does not require finite-dimensional invariant modules.

For each unipotent T put X_T = log(T), using the finite
nilpotent series. Let L be the Lie algebra generated by
all X_T inside the operator algebra. It is θ-invariant.
For any finite word in operators exp(t_j X_(T_j)), its
quartic norm is polynomial in the parameters, with
operator coefficients, and equals one at all integer
parameter tuples. It therefore equals one identically.
This works for inverses as well, since exp(−tX) is
also a polynomial. Polynomial vanishing over the integer
grid follows coefficientwise from the usual Vandermonde
argument, regardless of the dimension of the space acted on.

Each iterated Lie bracket Y of the X_T is the leading
coefficient of a formal group commutator word in
exp(tX_T): recursively, a commutator of words with
leading terms t^r U and t^s V has leading term
t^(r+s)[U,V], with the convention chosen accordingly.
In its norm the leading coefficient is
Y+θ(Y)+θ²(Y)+θ³(Y), which is therefore zero. By linearity
the norm operator vanishes throughout L. After extending
scalars by a fourth root of unity, L has a ℤ/4 grading
with zero grade zero. Kreknin gives derived length at
most an absolute k.

To transfer the result, work first with formal series.
The subgroup generated by the exp(tX_T) belongs to the
BCH group of tL[[t]]. Its derived series lies in the
exponentials of the corresponding derived Lie algebras,
since the BCH product and commutator series preserve
these ideals. Thus every value of δ_k on words in the
formal exponentials is one. Those words and their inverses
are polynomials as operators, so evaluating at t=1
gives the same identity for the subgroup generated by
the original unipotent elements.

In the product-module reduction this proves an absolute
bound for any class of congruence actions with a uniform
integer m such that (T−1)^m=0 on every coordinate module
for every conjugation T. The torsion-free quotient then
consists of unipotent operators, and the earlier
bounded-order kernel argument transfers solubility back
to a uniform finite derived-length bound. General
congruence images can contain nonunipotent operators.
The quotient by the normal subgroup generated by
unipotents remains to be controlled.

### Connected closures of cyclic algebraic operator groups

The same absolute derived-length bound holds for the group
generated by the connected cyclic closures of all algebraic
operators in H. Work over an algebraically closed field of
characteristic zero. For an algebraic operator T, the algebra
generated by T and T⁻¹ is finite-dimensional, even if the
module acted on is infinite-dimensional. Let C_T be the
Zariski closure of ⟨T⟩ in the group of units of this algebra.

For any finite word in operators from groups C_T of this
form, the quartic norm is a regular function of the selected
operators, with values in a finite-dimensional linear
subspace of the full operator algebra. Indeed only finitely
many products of basis vectors from the participating
finite-dimensional algebras occur in that expression.
The norm is one on the dense product of cyclic subgroups,
and therefore one on the whole product. This allows mixing
the cyclic closures with constant factors in H as well.

Let L now be the Lie algebra generated by all Lie(C_T).
It is invariant under θ, since θ carries C_T to C_(θ(T)).
Formal exponentials of tangent vectors lie in the formal
completion of C_T at the identity.
[Formal Lie correspondence](https://grothendiecksga.com/read/SGA3/en/VIIB-2.html)
Thus the leading commutator argument used for unipotents
again annihilates the θ-norm on L. Kreknin gives its
absolute derived-length bound k. The formal-exponential
group from these tangent spaces satisfies δ_k=1 by BCH.

For arbitrary words in C_T⁰, evaluate δ_k as a regular
map on a finite product of the connected groups C_T⁰
needed for the words. It is the identity on the formal
completion at the tuple of identities, by the formal
exponential isomorphism. The product is smooth and
irreducible. A regular function vanishing in this
completion vanishes on the product, since its local ring
at the identity tuple injects into its completion.
Applying this to the finitely many operator coefficients
proves δ_k=1 on the group generated by all C_T⁰.

In particular, the same bound holds on a subgroup
generated by algebraic operators whose cyclic closures
are connected, without a common finite-dimensional
invariant subspace. More generally the group generated
by all C_T⁰ is normalized by H, and every algebraic T
has some positive power in it since C_T/C_T⁰ is finite.
If every element of H is algebraic, quotienting H by
its intersection with that bounded-derived subgroup
leaves a periodic quartic splitting group. Controlling
that component quotient or handling operators of
infinite algebraic degree remains necessary in general.

### Polynomial-identity operator algebras give a derived-length bound

Let R be the characteristic-zero associative algebra
generated by H and J on the product module, or on any
faithful module with a full quartic splitting action.
If R satisfies a nonzero polynomial identity of degree d,
then H has derived length bounded in terms of d. No
finite-dimensional subquotients of the original module
are required.

Let N be the prime radical of R, the intersection of its
prime ideals. Its elements are nilpotent, so the kernel
H ∩ (1+N) is a subgroup of unipotent operators. It has
absolutely bounded derived length by the formal argument.
[The prime radical](https://projecteuclid.org/journals/journal-of-the-mathematical-society-of-japan/volume-24/issue-3/A-note-on-the-prime-radical/10.2969/jmsj/02430374.pdf)

For a prime quotient R/I, Posner's theorem embeds it in
a finite-dimensional central simple algebra. After
extending the central field to an algebraic closure, this
is a full matrix algebra of degree bounded by d, since a
multilinearization of the identity survives central
localization and scalar extension. The matrix degree is
at most d/2 by the minimal degree part of the
Amitsur–Levitzki theorem. Each prime ideal is invariant
under conjugation by J, which is an inner automorphism
of R, so the linear image H_I still has the full
quartic splitting action.
[Posner's theorem and PI degree](https://users.fmf.uni-lj.si/bresar/documents/YuriBaht.pdf)

The identity component of the Zariski closure of H_I
is soluble by the Lie algebra argument above. The finite
component group inherits the splitting relation, and
is soluble by Jabara's theorem. For an induced action
of order less than four, adjoin an abelian factor with
a quartic quarter-turn splitting action and project back.
Hence H_I is soluble, and its derived length is bounded
solely by d by Zassenhaus's theorem for soluble linear
groups. The map into the product of all H_I has kernel
H ∩ (1+N), so the bound for this kernel and the common
bound for all images give the result.
[Jabara's finite splitting theorem](https://link.springer.com/content/pdf/10.1007/s00013-026-02278-3.pdf)
[Zassenhaus's derived-length theorem](https://doi.org/10.1007/s10013-025-00745-y)

Consequently, a fixed polynomial identity on the
rationalized action algebra of a class of congruence
groups would give a uniform finite derived-length
bound for that class by the torsion-free product
reduction. The quartic condition so far gives a norm
identity on the group elements, not a polynomial
identity on arbitrary sums in R. Establishing such
an implication or finding a counterexample remains open.

### Central differences and a polynomial identity in class two

Write θ for conjugation by J on the characteristic-zero
operator group H. If S=TJ and z is central in H, then
S^j z = θ^j(z) S^j. Starting from Σ_(j=0)^3 S^j=0,
successively apply the linear operations that multiply on
the right by z and subtract multiplication on the left by
θ³(z), θ²(z), and θ(z). The coefficients commute, since
each is in the algebra generated by the center of H.
The operations eliminate the corresponding terms and give
the exact identity

    (z−θ(z))(z−θ²(z))(z−θ³(z)) = 0.

For a central z fixed by θ² there is a stronger
conclusion. Put W=1+S², so SW=−W and W commutes with z.
Comparing (SW)z and S(Wz) gives
(z−θ(z))W=0. Thus S²=−1 on the image of z−θ(z).
The sum of these images over central z fixed by θ² is
invariant under H and J, and taking T=1 also gives
J²=−1 there. Consequently θ acts as inversion on the
image of H on that sum, which is abelian.

In particular, suppose H is of class two and θ inverts
H′. Each z in H′ acts trivially on the image of z−z⁻¹
by the preceding abelian-action conclusion, so

    (z−1)²(z+1) = 0.

If z+1 is invertible for every z in H′, then (z−1)²=0.
This invertibility holds for the characteristic-zero
product of congruence images satisfying T−1 ∈ 4End(A_n):
coordinatewise z+1=2(1+2B_n) with the second factor
invertible, and scalar 2 is invertible after rationalizing.
Writing z_i=1+N_i, the N_i commute and square to zero.
Since z₁z₂ is also a commutator-subgroup element,
(N₁+N₂+N₁N₂)²=2N₁N₂=0. The coefficient algebra generated
by H thus has a square-zero ideal generated by H′−1,
and its quotient is commutative.

Adjoining J preserves the polynomial-identity conclusion:
the square-zero ideal is θ-invariant, and modulo that
ideal the enlarged algebra is a quotient of the crossed
product of a commutative algebra by a cyclic group of
order four. That crossed product embeds by its regular
action in four-by-four matrices over the commutative
algebra. The standard identity in degree eight therefore
takes values in the square-zero ideal upstairs, and
the product of two copies on disjoint variables is an
identity. This gives a fixed PI degree for this class-two
case using the central differences, without a bound on
the dimensions of the modules.

The elimination argument also applies to every central
element z of the coefficient algebra R_H generated by
H, with no assumption that z is a unit. If R_H is prime,
its center is an integral domain, so the three-factor
identity forces θ² to fix the center pointwise: if either
θ or θ³ fixes an element then θ² does too. If θ acts
nontrivially on that center, take z−θ(z) nonzero. Apply
the two-factor conclusion for this z with arbitrary T
and with T=1, and subtract to get

    (z−θ(z))(T θ(T)−1) J² = 0.

Cancel J², and use that a nonzero central element of a
prime ring is not a zero divisor in that ring. Hence
θ acts by inversion on H and H is abelian. Thus a prime
noncommutative coefficient algebra can occur only when
the splitting action fixes its center pointwise.

### Removing the inversion hypothesis in class two

For a torsion-free characteristic-zero operator group H of
class two with the full quartic operator identity, suppose
z+1 is invertible as an operator for every z in H′. This
holds in particular under the stronger endomorphism-ring
congruence from the preceding section. Then the algebra
generated by H and J satisfies a fixed polynomial identity,
without assuming θ inverts H′.

Extend scalars by i and let Z be the commutative center
of the algebra generated by H. It is θ-invariant. The
central difference identity holds for all z ∈ Z. If z
is a θ-eigenvector of degree 1 or 3, its three factors
are nonzero scalar multiples of z. Thus z³=0 on each
of these two eigenspaces. Polarizing the cube within a
single eigenspace makes every threefold product in that
eigenspace zero, since Z is commutative and the field
has characteristic zero. The ideal N of Z generated
by the two odd eigenspaces therefore has N⁵=0.
For any z ∈ Z, the difference z−θ²(z) belongs to N.

For z ∈ H′, put u=zθ²(z)⁻¹ and v=zθ²(z), so uv=z²
and u−1 ∈ N. The element v is fixed by θ². Since v
is central, vθ(v) is fixed by θ and therefore has
fourth power one by the splitting identity. Torsion
freeness gives vθ(v)=1. Thus v is a central derived
element inverted by θ. The earlier central-difference
argument gives (v−1)²=0. As z varies in H′, the
elements v form a subgroup, since H′ is central.
Polarizing by products in this subgroup shows that the
ideal M in Z generated by these v−1 is square-zero.

It follows that z²−1 belongs to N+M for every z ∈ H′
and (N+M)⁶=0. For any six such z, the product of their
displacements z−1 is itself zero: multiply it by the
invertible product of their z+1 to obtain the product
of their z²−1. Thus the ideal generated by H′−1 in
the coefficient algebra has sixth power zero. It is
θ-invariant and the quotient by it is commutative.
As before, after adjoining J the quotient is an image
of a crossed product embedded in four-by-four matrices
over a commutative algebra. The product of six standard
identities of degree eight, using disjoint variables,
is therefore an identity of degree 48 upstairs.

### Iteration along the lower central series

The preceding proof works for a θ-invariant subgroup
C ≤ Z(H) ∩ H′ in place of H′. The only torsion-freeness
used there is the absence of elements of order two,
to deduce vθ(v)=1 from its fourth power. Thus under
that condition the ideal generated by C−1 has sixth
power zero.

For a nilpotent operator group H of class c, assume
h+1 is invertible for every h∈H. Adjoin all these
inverses to the coefficient algebra before also
adjoining J. The condition holds for the strong
congruence product groups described above. The
augmented coefficient algebra still has θ acting on
it, and any central group element commutes with the
adjoined inverses. In every quotient of this algebra
the plus-one operators remain invertible, so each
quotient image of H has no elements of order two:
if h²=1 then (h−1)(h+1)=0 gives h=1.

For c≥2 take C=γ_c(H). The ideal generated by C−1 is
θ-invariant and has sixth power zero, including after
adjoining J because the group of conjugations by J
preserves the generators. Modulo that ideal the
operator image of H has class at most c−1, retains
the quartic identity, and still has the adjoined inverses.
Inductively start at the abelian case, where the
coefficient algebra with inverses is commutative and
adjoining J gives a quotient of the cyclic crossed
product, with standard identity of degree eight.
At each step the product of six copies of the quotient
identity is an identity upstairs. This gives degree
at most 8·6^(c−1) in the original operator algebra.
It bounds the PI degree with no module dimension
bound, but still depends on the nilpotency class of H.

### Abelian normal subgroup algebras modulo the nilradical

Let B be an abelian normal θ-invariant subgroup of the
characteristic-zero operator group H. Let C be the
commutative algebra generated by B, and let N be its
nilradical. The image of H acting by conjugation on C/N
is abelian. To see this, fix T in H and put S=TJ and
σ=Ad(S) on C. This is an automorphism of order dividing
four. The operator norm for S and the central elimination
calculation give

    (z−σ(z))(z−σ²(z))(z−σ³(z))=0  for every z in C.

Only commutativity of C and its invariance under σ enter
that calculation. Extend scalars by i. Every vector of
odd σ-degree has cube zero, so σ² acts trivially on
C/N, by the eigenspace decomposition. This holds for
every T and for T=1. On C/N, write τ_T for conjugation
by T. Then (τ_T θ)²=1 and θ²=1, whence conjugation by
θ acts by inversion on the group of all τ_T.
That image is abelian.

In particular, for h in H′ and b in B, their group
commutator is one modulo N. Its displacement is
nilpotent, so it is unipotent on the original module.
The subgroup [H′,B] lies in the bounded-derived subgroup
generated by unipotent operators, and in fact is abelian
since it is contained in B. This is a restriction on
conjugation on arbitrary abelian normal subgroup algebras,
without an assumption of bounded dimension or a
powerful-embedding condition.

### A class-independent bound for locally soluble operator groups

Assume in the characteristic-zero quartic operator setting
that h+1 is invertible for every h in H. If H is nilpotent,
then each element of H′ is unipotent, independently of
the nilpotency class of H. Work in the algebra generated
by H, J, and the plus-one inverses, and take any prime
quotient. The projected group still has invertible
plus-one operators and inherits the quartic action.
If its nilpotency class is c≥2, the central-factor
argument shows that the ideal generated by the
displacements of its last lower central subgroup has
sixth power zero. In a prime ring that ideal must be
zero, so the projected group has class at most c−1.
Repeat inside the same prime quotient to obtain an
abelian image. Thus every displacement from H′ lies
in the prime radical of the augmented algebra and is
nilpotent. This conclusion about H′ also holds for
locally nilpotent H: for each derived element, take a
finite list of entries expressing it as a product of
commutators, and generate a subgroup from those entries
and their four θ-translates.

For soluble H with the full quartic splitting action,
the theorem of Makarenko and Khukhro gives that H′
is nilpotent. If the action has order less than four,
one may adjoin a quarter-turn on an abelian factor to
apply the theorem. Apply the previous argument to H′:
every element of H″ is unipotent. The unipotent-generated
subgroup has absolutely bounded derived length, so H
has derived length at most k+2 with the same absolute
Kreknin bound k as above. For locally soluble H the
same proof applies inside each finitely generated
θ-invariant subgroup, yielding the same bound on H.
[Makarenko and Khukhro, Groups with Largely Splitting Automorphisms of Orders Three and Four](https://geodesic.mathdoc.fr/item/AL_2003_42_3_a2/)

Therefore local solubility of the torsion-free product
quotient under strong congruence would suffice for the
uniform finite bound. This uses the central-factor argument
without a bound on nilpotency class or PI degree. It
does not establish local solubility of that quotient.

### Strong 2-adic congruence makes algebraic cyclic closures connected

The rationalized product module is naturally a ℚ₂-vector
space, since the finite coordinate modules are ℤ₂-modules.
Suppose coordinatewise T−1=4B_n as an endomorphism. If T
is algebraic over ℚ₂ on the product module, all roots λ
of its minimal polynomial satisfy v₂(λ−1)≥2. Indeed
extend scalars to a finite extension K of ℚ₂ containing
λ. Its integer ring is finite free over ℤ₂, so it
commutes with the coordinate product. If v₂(λ−1)<2,
then (4/(λ−1))B_n is nilpotent on each finite extended
coordinate module, and 1−(4/(λ−1))B_n is invertible
there. The coordinate inverses induce an inverse on the
rationalized product, so T−λ is invertible on the
extended module. This contradicts the occurrence of λ
in the minimal polynomial, by its primary decomposition.

The eigenvalues therefore generate a torsion-free
multiplicative group: all lie in 1+4O_K, where the 2-adic
logarithm is injective. For an algebraic operator this
implies its cyclic Zariski closure is connected, by
applying the cyclic matrix criterion to the regular
representation of the finite-dimensional algebra generated
by T. Hence the subgroup generated by all algebraic
operators in the strong congruence product has absolutely
bounded derived length by the connected-closure argument.
Operators of infinite algebraic degree are still possible
and are not covered by this argument.
[Connected cyclic matrix groups](https://rendiconti.dmi.units.it/volumi/53/017.pdf)

### Infinite algebraic degree in the diagonal strong-congruence family

In the diagonal example with A_n = (ℤ/2^nℤ)² and
T(u)=diag(u,u⁻¹), put C=ℚ₂ ⊗_(ℤ₂) ∏(ℤ/2^nℤ).
For a tuple u from the congruence units, scalar u in C
is algebraic over ℚ₂ exactly when it differs by a
nilpotent element of C from a tuple taking only finitely
many constant values in 1+4ℤ₂, reduced at each coordinate.

For the forward direction let p be a nonzero polynomial
annihilating u. Clear denominators and choose integral
lifts u_n. Vanishing in C means v₂(p(u_n)) ≥ n−b for
some fixed b. Factor p in a finite extension of ℚ₂.
If its degree is d, then for every sufficiently large n
some root α has v₂(u_n−α) ≥ (n−b−v₂(a))/d, where a is
the leading coefficient. A root outside ℚ₂ has bounded
possible proximity to ℚ₂ because ℚ₂ is complete and
closed in that extension. Thus for large n the chosen
root lies in ℚ₂, and the high proximity to u_n implies
it lies in 1+4ℤ₂. Choose such a root in each coordinate.
The d-th power of the resulting difference has bounded
coordinate orders and hence vanishes in C. The converse
follows by taking a product of the linear root factors
for the finitely many constant values, raised to the
nilpotency index of the difference. Since the operator
T(u) has scalar u on its first summand and u⁻¹ on its
second, it is algebraic exactly when scalar u is.

There can be a large quotient by these algebraic
operators even in this abelian example. Choose
countably many tuples u_j so that every finite list of
values from {1,5,9,13,…} occurs in their corresponding
coordinates infinitely often as n grows. This is possible
by scheduling the countably many finite prescriptions.
For any nonzero finitely supported integer vector (m_j),
the monomial ∏u_j^(m_j) then takes infinitely many
distinct constant 2-adic values on infinite subsequences:
fix all but one nonzero coordinate at 1 and vary the
other through that list. A nonzero polynomial over ℚ₂
cannot vanish on all those values, and evaluation at
any nonroot gives unbounded coordinate orders along
its subsequence. Hence no such monomial is algebraic.
The quotient of the diagonal group by its algebraic
subgroup contains a free abelian subgroup of countable
rank. Thus neither generation by algebraic operators nor
periodicity of their quotient can be assumed in the
strong-congruence reduction.

### A self-centralizing abelian subgroup survives strong congruence

Consider the torsion-free product quotient Q of finite
strong congruence images H_n, with T−1 ∈ 4End(A_n).
It has a θ-invariant abelian normal subgroup C with
C_Q(C)=C. This uses unique roots in the operator
representation and the finite 2-group centralizers.

First, squaring is injective in Q. In each coordinate,
if X=U−V and U−1=4B, V−1=4D, then

    U²−V² = 2(1+2L_B+2R_D)(X),

where L_B and R_D denote left and right multiplication.
The operator in parentheses is invertible on the finite
additive endomorphism ring, since its deviation from
one is divisible by two. Thus bounded additive orders
of the coordinate square differences imply bounded
orders of the original differences. Rationalizing gives
U=V whenever U²=V². Iteration gives uniqueness of
2-power roots, and therefore the centralizer of any
2-power of an element equals its centralizer.

For each n choose B_n maximal among abelian normal
subgroups of H_n ⋊ ⟨θ⟩ contained in H_n.
Then C_(H_n)(B_n)=B_n. Otherwise the nontrivial normal
subgroup C_(H_n)(B_n)/B_n of the ambient 2-group
quotient would contain a central element of order two.
Its preimage together with B_n would be a larger
normal abelian subgroup. Let B be the image of
∏B_n in Q.

If h in Q centralizes B, choose a representing tuple
(h_n). There is a common s such that every [h_n,b_n]
with b_n in B_n has order dividing 2^s. Otherwise
choosing a witness independently in each coordinate
would give a tuple of commutators of unbounded order.
For any such commutator z its displacement is killed
by 2^s. Also h_n^(2^s)−1 belongs to
2^(s+2)End(A_n), by repeated squaring. Hence this power
of h_n commutes with z. The expression for
[h_n^(2^(2s)),b_n] in the abelian normal subgroup B_n
is a product of the conjugates of z through 2^(2s)
successive powers of h_n. They repeat with period
dividing 2^s, so this product is one, since a block
of 2^s conjugates has order dividing 2^s. It follows
that h^(2^(2s)) belongs to B.

Now put C=C_Q(B). Each member of C has a 2-power
in B, which lies in the center of C. Unique roots
then make C abelian. It is normal and θ-invariant
since B is, and C_Q(C)=C since C contains B.
The reduced algebra generated by C therefore gives
an abelian quotient of the conjugation action on C,
while the kernel of reduction can still contain
nontrivial unipotents. Controlling that kernel is
needed to turn self-centralization into a derived bound.

### The remaining derived action is linear on unipotent logarithms

Let C be the self-centralizing abelian normal subgroup of
Q above. Let U ⊆ C consist of its unipotent operators.
Because C is abelian, U is a subgroup, and log maps it
injectively to an additive group. Put W=span_ℚ log(U).
Conjugation on W is equivariant for Q and θ. The restricted
operator J_W induced by θ has the full norm identity:
in the semidirect extension by θ the norm on an element
of U times a coset representative is the product of its
four conjugates. Taking log turns that product into
the sum of the four linear images on W.

By the reduced abelian normal subgroup algebra result,
Q′ acts trivially on C/U. Let K be the kernel of its
action on W. The conjugation action of K on the abelian
group C is the identity on both U and C/U. Such
automorphisms form an abelian group: in additive notation
their displacements map C into U and kill U, and hence
every product of two displacement maps vanishes.
Therefore K′ centralizes C and belongs to C, so K is
metabelian. A derived-length bound l on the action of
Q′ on W would give derived length at most l+3 for Q.
If U=1, the stronger conclusion Q′≤C follows directly.

The space W is already spanned by logarithms of
unipotent elements of B, the image of the product of
the finite abelian subgroups. Every element c of C
has a 2-power in B by the centralizer argument, and for
unipotent c one has log(c^(2^j))=2^j log(c).
In the original product representation the conjugation
by any h_n on the full additive endomorphism group is
strongly congruent to one: h_n−1 and h_n⁻¹−1 are both
divisible by four in End(A_n), so
F ↦ h_n F h_n⁻¹−F is divisible by four as an additive
endomorphism. Thus W embeds into a rationalized
strong-congruence representation by restriction. The
full norm on W alone does not assert that it holds
on the entire ambient additive endomorphism module.

One can arrange the full norm on finite additive modules
containing these logarithms. For b ∈ B_n take the finite
congruence logarithm and restrict it to 4A_n. This is
additive on the commuting group B_n by the commuting
logarithm calculation above. Its kernel is precisely
the subgroup of elements of order dividing four.
Indeed its vanishing on 4A_n implies b acts trivially
there by the one-variable exponential identity. Conversely
if b acts trivially there, its displacement is killed by
four, and every term of the finite logarithm vanishes
on 4A_n. Write Λ_n for the image, a finite additive
subgroup of End(4A_n). Conjugation on Λ_n now has the
full quartic norm in each coordinate, by additivity
applied to the four conjugates in B_n.

For a unipotent element represented by a tuple b_n,
write F_n=b_n−1. Some fixed power F_n^m has uniformly
bounded additive order, because the induced characteristic-zero
operator is unipotent. In the coordinate logarithm all
higher terms have uniformly bounded order as well:
for k≥m write F_n^k/k as (4^(k−m)/k) F_n^m D_n^(k−m),
choosing an endomorphism D_n with F_n=4D_n.
If the coefficient still has a denominator, absorb it
using F_n^m=4^m D_n^m before evaluating. Multiplying
a term by the remaining power of two in its denominator
then makes it a multiple of F_n^m. The losses
v₂(k)−2(k−m) are bounded above as k varies, so the
tail has uniformly bounded additive order and vanishes
upon rationalization, and the coordinate
logarithms recover the usual nilpotent logarithm.
Restriction to 4A_n loses only additive order at most
four in each endomorphism, so it remains faithful
after rationalization. Consequently W embeds into the
rationalization of ∏Λ_n. This keeps the finite coordinate
norm but still only gives strong congruence in the
ambient endomorphism modules, since the division
operators need not preserve Λ_n.

### Strong congruence need not descend to the finite logarithm modules

Let Λ be an invariant subgroup of a finite abelian
2-group E, and let T−1 be divisible by four in End(E).
Then (T−1) restricted to Λ is divisible by four in
End(Λ) if its image lands in 4Λ. To see the sufficiency,
split Λ into cyclic summands. For a generator of order
2^a, the image can be written as four times a vector
of order at most 2^a: its components have fourth roots
because the image lies in 4Λ, and its own order is at
most 2^max(a−2,0) because of ambient divisibility.
For a=0,1 one takes the zero root, since the image
vanishes. Taking these roots on the generators defines
the required endomorphism. The missing condition is thus
image containment in the intrinsic fourth multiples.

The containment can fail even on a finite logarithm
module of the self-centralizer construction. Let
R=(ℤ/2^nℤ)[i] with n≥7 and let A=R³. On the first two
coordinates take the translation lattice
V=4R e₁ ⊕ 16R e₂, implemented as shears from the
third coordinate. Let L consist of 1+aE_(2,1) with
a ∈ 4R. It preserves V and generates with the
translations a strong congruence 2-group H.
In the ordered basis e₂,e₁,e₃ its matrices are upper
triangular with all diagonal entries one. Set
J=diag(i,−i,−1) in the original basis. It normalizes
the translations and L, and TJ has the three diagonal
entries i,−i,−1 in some order for any T in H.
Cayley–Hamilton over the commutative ring R gives
1+TJ+(TJ)²+(TJ)³=0, so conjugation by J is a full
splitting action. It has exact order four on the
translation shears.

The centralizer of the translations is the translations
together with those L whose a is killed by four.
This is itself a normal abelian subgroup of the
extension by J and is maximal among abelian subgroups
containing the translations. The extra L elements
have order at most four, so disappear in their
logarithms restricted to 4A. The resulting finite
logarithm module Λ identifies with the translation
lattice 4R e₁ ⊕ 16R e₂ over the shortened coefficient
ring ℤ/2^(n−2)ℤ[i]. Conjugation by 1+4E_(2,1)
has displacement taking 4e₁ to 16e₂. This is
primitive in the second summand of Λ and does not
belong to 4Λ. Thus the finite-logarithm construction
cannot be iterated simply by assuming the same strong
congruence on its intrinsic additive module.

### The order filtration still controls powers and bounded-order kernels

On a finite abelian 2-group Λ, suppose each displacement
F=T−1 lowers the order of every input by at least two
powers of two, down to order one. Restrictions of strong
ambient congruence operators satisfy this condition,
whether or not their images lie in 4Λ.

For an input x for which F(x) has order 2^b with b≥2,
the two terms in (T²−1)x=2F(x)+F²(x) have orders
2^(b−1) and at most 2^(b−2), respectively. Their sum
therefore has order exactly 2^(b−1). If b≤1 both
terms vanish. This proves pointwise that (T²−1)x and
2(T−1)x have the same order. The new displacement
still lowers orders by at least two powers, so the
same proof iterates to all 2-powers of T.

In particular the operators of order at most 2^i are
exactly the kernel of restriction to 2^iΛ. Their
displacements have images of exponent dividing 2^i,
and products of at least ⌈i/2⌉+1 of these displacements
are zero, since every further outer factor lowers
the order by two powers. Their subgroup is therefore
nilpotent of class at most ⌈i/2⌉, just as under intrinsic
strong congruence. The bounded-order product reduction
and its faithful characteristic-zero representation
apply unchanged to these finite logarithm modules.
This avoids assuming intrinsic congruence in those two
steps, though the unique-roots and abelian-centralizer
arguments still used ambient endomorphism divisibility.

### Unique roots can fail on invariant submodules

The order-lowering condition alone does not give unique
2-power roots after rationalization. This can fail even
for an invariant submodule of an ambient strong
congruence action satisfying the full quartic norm.

Fix m≥3. In an ambient free module over ℤ/2^(2m+2)ℤ
use basis vectors ē_j for 0≤j≤m, and write e_j=2^(2j)ē_j.
In their subgroup the order of e_j is 2^(2+2(m−j)).
Let F send ē_j to 4ē_(j+1) for j<m and send ē_m to
zero. Then F sends e_j to e_(j+1). Put V₀=1+F.
Take two copies of this source module and an extra
target with basis ȳ, and put y=2^(m+2)ȳ of order 2^m.
Let Λ be the sum of the two e_j subgroups and ⟨y⟩.

Let V act by V₀ and V₀⁻¹ on the two sources and by
one on the target. Define X from the first source
to the target by ē_j ↦ (−1)^j 2^(m+2−j)ȳ and set it
zero on the other summands. Its coefficients are
divisible by four in the ambient module. On Λ we have
X(e_j)=(−2)^j y, so XV=−X, including the final
coordinate since (−2)^m y=0. Also VX=X and X²=0.
Thus U=V+X is distinct from V on Λ, but

    U² = V² + VX + XV + X² = V² on Λ.

Take J to be the quarter-turn exchanging the two
sources and −1 on the target. It preserves Λ and
inverts V by conjugation. The group generated by
V, 1+X and their J-conjugates consists of strong
congruence operators preserving Λ, and contains
U=V(1+X). For any T in this group the operator TJ
has square −1 on the source quotient, while TJ is
−1 on the target. Hence 1+(TJ)² has image in the
target, and 1+TJ kills that image. This is the full
quartic operator norm in the ambient module and on Λ.
The action on the ambient group has exact order four
because J² negates the translation displacements.

Taking these restricted modules for increasing m gives
two tuples with equal squares and distinct images after
rationalization: their differences send e₀ to elements
of unbounded order. Thus neither the full quartic norm
nor the ambient congruence guarantees unique roots on
an invariant submodule. The construction does not
identify these particular submodules with the finite
logarithm modules from the self-centralizer argument.

### Intrinsic congruence can fail at any prescribed depth on finite logarithm modules

Fix a power depth s, put m=2^s, and choose N>2m+8.
In a free source module over ℤ/2^Nℤ with basis ē_j for
0≤j≤m, set e_j=2^(2j)ē_j and let F send ē_j to
4ē_(j+1), with the last image zero. Thus F sends e_j
to e_(j+1). Take two copies of the source and let V
act by V₀=1+F on the first and V₀⁻¹ on the second.
Let L be the sum of the subgroups generated by the
e_j in both sources. The group H is the affine group
generated by V and translations by 4L, represented
on the two sources plus one extra scalar coordinate.
Every displacement is divisible by four in the
ambient endomorphism ring.

Take J to be the quarter-turn exchanging the sources,
and −1 on the extra scalar coordinate. It normalizes
H and inverts V by conjugation. For all T in H, the
operator TJ has square −1 on the two-source subspace
and is −1 on the scalar quotient. So 1+TJ takes the
whole module into the source subspace, where
1+(TJ)² vanishes. This proves the full operator norm.
The action on the ambient group has exact order four
by its action on translations.

The centralizer B of the translations is abelian and
normal in the extension by J, and is maximal abelian
there among subgroups of H containing the translations.
In fact it adds exactly the powers of V acting trivially
on 4L. The order of V is 2^(N−2) by the power-displacement
identity. A power V^k acting trivially on 4L must have
k divisible by 2^(N−4), by the e₁ term of its action
on 4e₀. Hence the added cyclic subgroup has order at
most four, and its finite logarithms vanish on the
fourth-power ambient module. The finite logarithm
module Λ for B consists of the translation coordinates
4e_j in both sources, now reduced modulo 2^(N−2).

On the first source, (V^(2^s)−1)(4e₀) has e_m term
4e_m with coefficient one relative to the generator
4e_m of Λ. This is the top binomial term; all earlier
terms land in different summands. In particular the
displacement does not lie in 4Λ. The same remains true
on 2^aΛ and after quotienting that module by its
elements killed by 2^b, for any fixed a,b, by taking
N sufficiently large. The top component then still
has a primitive nontrivial image. Thus even for actual
finite logarithm modules, a uniform extra power depth
and a uniform bounded-torsion quotient cannot restore
intrinsic congruence. The example is metabelian and
does not preclude a direct derived-length bound.

### Homocyclic envelopes recover strong congruence at bounded exponent spread

Let Λ be a finite abelian 2-group with cyclic summand
orders 2^(e_i), and put e=max e_i. Embed Λ into the
homocyclic module E=(ℤ/2^eℤ)^d by sending its i-th
generator to 2^(e−e_i) times the i-th basis vector.
An endomorphism F of Λ that lowers the order of every
element by two powers has a lift divisible by four
in End(E). Indeed its coefficient f_(i,j) from the
j-th summand to the i-th has valuation at least
max(0,e_i−e_j+2) when nonzero, because the image order
is at most 2^max(e_j−2,0). The ambient coefficient
2^(e_j−e_i) f_(i,j) is therefore integral and
divisible by four. Thus any order-lowering displacement
T−1 lifts to a strong congruence automorphism of E.

An arbitrary automorphism of Λ also has an invertible
ambient lift. The same coefficient calculation without
the two-power gain gives an integral endomorphism.
Lifting its inverse as well, their products fix Λ
pointwise. Any endomorphism vanishing on Λ has its
j-th column divisible by 2^(e_j), so the products
are the identity modulo two. Hence both lifts are
invertible in the ambient finite matrix ring.

Now suppose the modules Λ_n have uniformly bounded
exponent spread, meaning that all nontrivial cyclic
summands in coordinate n have exponents between
e_n−b and e_n for a fixed b. The product of the
embeddings into E_n becomes an isomorphism after
rationalization: their cokernels are killed by 2^b.
Consequently any choices of lifts induce the same
operator action on the rationalized product. In
particular, the lifted J has order dividing four
there and the full norm identity on Λ survives on
the rationalized envelope. This recovers a strong
congruence representation in characteristic zero
without needing an intrinsic division by four on
Λ_n or an exact quartic identity on each envelope.

One can also recover the self-centralizer argument
in this bounded-spread case. Use the group of all
strong lifts restricting to H_n and a lift of J.
The generated ambient group is a 2-group: it maps
onto the finite 2-group generated on Λ_n, and the
kernel fixes Λ_n pointwise and is contained in the
kernel of reduction modulo two. The finite maximal
abelian normal subgroup and centralizer argument
then works on the ambient modules. Since the
rationalized envelope equals the original product
module, it gives a self-centralizing invariant
abelian normal subgroup in the same torsion-free
quotient. The argument does not handle logarithm
modules whose cyclic exponents have unbounded spread.

### The canonical power and torsion sections can miss all large action

For each N take A_N to have one cyclic summand of each
order 2,4,…,2^N, with generator e_j of order 2^j.
Define F(e_j)=8e_(j+1) for j<N and F(e_N)=0.
This lowers input orders by at least two powers of two.
Let V=1+F. On two copies of A_N take the cyclic action
generated by T=diag(V,V⁻¹) and let J be the quarter-turn
exchanging the copies. Then for every power U of T,
(UJ)²=−1, proving the full operator norm. The displacement
of T on e_(N−1) in the first copy has order 2^(N−3).
Thus the rationalized product action is nontrivial.

Nevertheless none of the following canonical kinds of
sections can have both bounded exponent spread and
unbounded exponent in this family:

- In 2^a A_N / 2^b A_N for 0≤a<b, a summand of exponent
  a+1 contributes order two whenever the section is nonzero.
- In A_N[2^b] / A_N[2^a] for 0≤a<b,
  that same summand contributes order two.
- In A_N[2^b] / (A_N[2^b] ∩ 2^a A_N) for a,b≥1,
  the summand of order two survives unchanged.

The same assertions hold on the doubled modules.
Hence any family of such sections, allowing different
a,b in each coordinate but imposing bounded spread,
has bounded exponent and vanishes on rationalization.
This is a nontrivial quartic action that those
bounded-spread sections do not detect. A replacement
needs different subquotients, or a method that keeps
the interactions across unequal cyclic exponents.

### Duality swaps order lowering and power-image congruence

For a finite abelian 2-group A write A* for its
character group. An endomorphism F lowers orders by
two powers exactly when its dual F* has image in
4A*. Indeed A[4] is killed by F, so F* has image
in its annihilator 4A*. Conversely, if F* has
image in 4A*, it sends 2^j A* into 2^(j+2) A*
for each j. Taking annihilators gives
F(A[2^(j+2)]) ⊆ A[2^j], as required. Accordingly
F(A) ⊆ 4A is dual to F* lowering orders by two.

For a group action use the contragredient
T^∨=(T⁻¹)* so that the action remains multiplicative.
If T−1 lowers orders, so does T⁻¹−1, and hence
T^∨−1 has image in 4A*. The same rule applies to J.
The full quartic operator norm survives: the inverse
of an operator satisfying 1+S+S²+S³=0 satisfies the
same polynomial, and taking duals preserves it.

It follows that the earlier centralizing-square
argument applies to the dual of an order-lowering
logarithm module. If J² centralizes the conjugation
image on A, the image of the derived subgroup
centralizes 2A*. By duality it acts trivially on
A/A[2]. This is a uniform bounded-torsion conclusion
on the original module, with no intrinsic strong
congruence assumption.

Also, if an order-lowering action is equivalent
to its contragredient via an invariant perfect
pairing, its displacements have image in 4A as well
as lowering orders. The cyclic-generator lifting
argument above then makes them divisible by four
in End(A). This gives a precise sufficient condition
for restoring strong congruence on a logarithm
module. In general the modules need not come with
such a pairing, and J² need not centralize the
conjugation image.

### The norm-two subgroup gives an abelian quotient without square roots

For any group H with automorphism θ, let L be the subgroup
generated by u(x)=xθ(x) for all x. This subgroup is normal.
First θ²(a)a⁻¹ belongs to L, since it is the product of
u(θ(a)⁻¹)⁻¹ = θ²(a)θ(a) and u(a)⁻¹.
Also

    u(a b θ(a)⁻¹) = a u(b) θ²(a)⁻¹.

Multiplying on the right by θ²(a)a⁻¹ shows that the
conjugate of u(b) by a lies in L. The quotient H/L
is abelian because θ acts on it as inversion. No
existence of square roots was used.

Under the full quartic splitting identity, θ² inverts
every u(x). Thus L is generated by elements inverted
by θ², and is θ-invariant. In a torsion-free quartic
group θ has no nonidentity fixed element. If L is
locally nilpotent, Kovács's theorem for groups
generated by the elements inverted by the squared
action gives class at most three for L. If the
restriction to L has order dividing two, the
splitting identity and torsion-freeness make L
abelian directly. In either case H has derived
length at most three, using the abelian quotient.
This uses local nilpotency of the norm-two subgroup
rather than of all of H.
[Kovács, Groups with regular automorphisms of order four](https://archives.maths.anu.edu.au/people/Kovacs/K004.pdf)

For a characteristic-zero operator group with the
full operator norm, L also acts trivially on the
reduced algebra of every invariant abelian normal
subgroup. Indeed θ acts by inversion on the
conjugation image on that reduced algebra by the
central-difference argument, making each u(x) act
trivially. Local nilpotency of L in the torsion-free
congruence product quotient is still unproved.

### Nilpotent orbits give unipotent norm-two operators, but need not occur

Let H be a characteristic-zero quartic operator group
in which T+1 is invertible for every T in H. If the
subgroup generated by the four θ-translates of x is
nilpotent, then xθ(x) is unipotent. Work in the augmented
algebra of that orbit subgroup with J and plus-one
inverses. In every prime quotient its group image is
abelian by the central-factor argument above. Hence
the coefficient algebra of its group image and the
adjoined inverses is commutative. The central difference
identity makes the ideal generated by its odd θ-eigenspaces
nilpotent of index at most five after scalar extension
by i. It is θ-invariant, so the extended ideal remains
nilpotent after adjoining J and is zero in the prime
quotient. Equivalently, one can first work over a
characteristic-zero field containing i throughout.
Thus θ² is trivial on the coefficient algebra there.
The quartic splitting identity makes xθ(x) an involution
or the identity, and its plus-one inverse rules out a
nontrivial involution. Its displacement therefore lies
in the prime radical of the augmented algebra and is
nilpotent. If every single orbit subgroup is nilpotent,
the norm-two subgroup has the absolute derived-length
bound for groups generated by unipotents.

The hypothesis is genuinely stronger than the finite
coordinate assumptions. In the strong congruence
affine shift example used for finite logarithms, take
the chain length m tending to infinity and ambient
exponent N≥2m+8. In each coordinate choose x as
translation by 4e₀ in the first source followed by V.
The element u=xθ(x) is a translation, with first
source coordinate 4e₀ since θ exchanges the sources
and inverts V. Repeated commutation with x on the
translation group applies V−1, up to convention.
Its r-fold iterate on u has first coordinate 4e_r
whenever r≤m. For each fixed r those coordinates
have orders tending to infinity. Thus the group
generated by the orbit of the tuple x in the
torsion-free quotient is not nilpotent. This example
is metabelian and its norm-two element is unipotent.
Consequently proving all single-orbit subgroups
nilpotent would be too strong for the product reduction.

## Uniform derived-length bound for quartic congruence actions

The norm-two operators are unipotent in the product
quotient under weak image congruence alone. This
settles the derived-length question for this class of
operator actions and for its order-lowering dual class.

First work over characteristic zero, with the full
operator norm and let u=xθ(x). The splitting identity
gives θ²(u)=u⁻¹. Applying that identity to u itself
gives [u,θ(u)]=1, since its norm is
u θ(u) u⁻¹ θ(u)⁻¹. Thus the algebra generated by the
θ-orbit of u and its inverses is commutative and
θ-invariant. Apply the central-difference calculation
with S=J to this algebra: centrality in the whole
group is unnecessary, since only commutativity of
the chosen algebra and normalization by J are used.
For every z in the algebra,

    (z−θ(z))(z−θ²(z))(z−θ³(z))=0.

As before, over a field containing i, each of the
two odd homogeneous subspaces has all triple products
zero, and the ideal they generate has fifth power
zero. Since θ² sends u−u⁻¹ to its negative, this
difference belongs to that ideal. Consequently

    (u²−1)⁵=0.

Thus if u+1 is surjective, or injective, u is
unipotent. This conclusion requires neither local
nilpotency of the orbit subgroup of x nor an
assumption about the algebraic degree of x.

Now let H_n be any finite operator groups with the
full quartic norm on finite abelian 2-groups A_n and
(T−1)A_n ⊆ 4A_n for every T in H_n. For any T,
the finite quotient A_n/(T+1)A_n is killed by two:
on this quotient 2 is the negative of T−1, so twice
the quotient lies in four times itself and is zero.
Choosing preimages coordinatewise shows that every
T+1 is surjective on the rationalized product of
the A_n. Therefore every norm-two generator of the
torsion-free operator quotient is unipotent there.

The subgroup generated by all unipotent operators
has derived length at most the absolute bound k
from the formal Lie argument. It contains the
norm-two subgroup, which is normal with abelian
quotient. The torsion-free operator quotient
therefore has derived length at most k+1. The
bounded-order kernel argument then gives an
absolute derived-length bound for the original
finite groups H_n. Equivalently, if their derived
lengths were unbounded, a sequence of values of
δ_(k+1) of unbounded coordinate orders would
survive in the quotient and contradict the bound.

Order-lowering actions on finite abelian 2-groups
satisfy the same conclusion by passing to the
contragredient actions: their displacements have
image in the fourth multiples and the full
operator norm survives. In particular this applies
to the finite logarithm modules above, without
intrinsic endomorphism divisibility, bounded
exponent spread, or unique roots. Combining with
the self-centralizer reduction gives an absolute
bound for the corresponding strong-congruence
groups as well. This still leaves the passage
from a general quartic cover to these full
congruence actions and the treatment of sections
where no such representation is available.

### A cubic bound for each norm-two displacement over finite modules

The same central-difference calculation works integrally
and gives a bound for individual norm-two values on a
finite weak-congruence module A. Let u=Tθ(T), and use
the commutative invariant ring generated by u and θ(u)
and their inverses. Put z=u−u⁻¹ and w=θ(z), so that
θ(w)=−z. For any r in this ring the difference identity is

    (r−θ(r))(r−θ²(r))(r−θ³(r))=0.

Substituting z, z+w and z−w gives, respectively,

    2z(z²−w²)=0,
    8zw(z+w)=0,
    8zw(z−w)=0.

Subtract the last two equations to get 16zw²=0.
The first then gives 16z³=0. Over characteristic zero
this improves the norm-two unipotence calculation to
(u²−1)³=0, without adjoining i.

On a finite abelian 2-group with weak image congruence,
2A ⊆ (u+1)A by the quotient argument above, and all
operators involved commute with u. In particular
8A ⊆ (u+1)³A, by iterating the containment. Since
z³=u⁻³(u−1)³(u+1)³, it follows that

    (u−1)³(128A)=0.

Thus every norm-two value is cubically unipotent on
the same fixed power subgroup of A. The dual statement
for an order-lowering action is cubic unipotence on
A/A[128], by contragredience and the corresponding
annihilator identity. This bounds individual generators
at finite level. A bound on the action of the subgroup
they generate still needs a joint argument.

### A finite certificate for a uniform bound on the generated action

The cubic bound on 128A gives a way to make the earlier
derived-length bound effective. In any group with an
automorphism θ, put u(x)=xθ(x). With the commutator
convention [x,y]=xyx⁻¹y⁻¹, one has

    [x,y] = u(xy) u(y)⁻¹ (y u(x)⁻¹ y⁻¹).

All three factors, including the inverse and the
conjugate, have cubic displacement on 128A. Consequently
a value of δ_(k+1), the balanced derived word at depth
k+1, can be evaluated as δ_k on 2^k products of three
cubic-unipotent operators on 128A. The number of factors
depends only on k.

To capture this finite pattern, take a unital associative
ring over ℤ with generators j and D_i, for 1 ≤ i ≤ 3·2^k.
Impose j⁴=1 and D_i³=0. Write g_i=1+D_i, with inverse
1−D_i+D_i². Impose the quartic splitting identity for
every word in the g_i and their j-conjugates, including
inverses, using θ=Ad(j). This is a recursively enumerable
list of polynomial relations. Every tuple of factors
above and the restriction of J evaluates this ring in
End(128A).

Over ℚ the ring acts faithfully on itself by left
multiplication. The group generated by the g_i and
their j-conjugates satisfies quartic splitting and is
generated by unipotents, so the formal Lie argument
applies. For k at least its absolute Kreknin bound,
δ_k on the prescribed products of triples is one
over ℚ. Thus there is a positive integer C such that
C times the displacement of that word is in the
integral relation ideal. Each such ideal membership
has a finite certificate, a finite sum of integral
polynomial multiples of the listed relations. Searching
these certificates for all k and positive C in parallel
terminates by the rational argument, without supplying
a numerical Kreknin constant to the search.

Let s be the 2-adic valuation of a certified C. Its odd
part acts invertibly on 128A. Every δ_(k+1) value of H
therefore acts trivially on 2^(s+7)A, and so does their
generated subgroup H^(k+1). The bounded-order kernel
at that depth has nilpotency class at most ⌈(s+7)/2⌉.
In particular k+1+⌈(s+7)/2⌉ is an effective uniform
derived-length bound for the full weak-congruence
actions. This yields a certificate search, with no
estimate on its size, and still assumes a full quartic
norm. The same bound transfers to the order-lowering
actions by duality.

### A direct depth-three bound for the quartic Lie algebra

The Lie step in the finite certificate can use k=3
without a general Kreknin bound. Let L have a ℤ/4
grading with L₀=0, and write A=L₁, B=L₂, C=L₃
in this paragraph. Thus [A,C]=[B,B]=0. Define

    P = [A,A],  Q = [C,C],  I = P ∩ Q,
    A' = [B,C], C' = [B,A].

Here brackets of subspaces denote their linear spans.
Jacobi gives [P,C]=[Q,A]=0. Since P and Q also commute
with B, their intersection I is central in L. For
a in A, b in B and c in C, Jacobi gives

    [[b,a],c] = −[a,[b,c]].

The left side belongs to Q and the right side to P.
Therefore [A,A'] and [C,C'] are contained in I.
Now L^(1) has homogeneous parts A', P+Q and C'.
Its second derived algebra has degree-two part in I:
the only contributions in that degree are [A',A']
and [C',C']. Its odd parts are contained in

    A'' = [Q,C'],  C'' = [P,A'],

because P commutes with C and Q commutes with A.
In fact A'' commutes with all of A. For q in Q,
c in C' and a in A, Jacobi expresses [[q,c],a]
using [c,a] and [q,a], both zero. Likewise C''
commutes with all of C. The two odd parts also
commute with each other by degree, and the even
part is central. Thus L^(2) is abelian and
L^(3)=0. This rules out derived length four
for any fixed-point-free quartic grading.

The rational certificate search above can therefore use δ₃
on eight products of three operators, with 24 cubic
displacement generators. A certified integer of valuation s
gives the bound 4+⌈(s+7)/2⌉ for the generated action.
The interpolation below gives an explicit bound with
the same depth-three word.

### A numerical bound by finite-degree interpolation

A large explicit bound can be obtained without running
the certificate search. Use the 24 operators g_i above
on 128A, and put X_i=2(g_i−1)−(g_i−1)². Then X_i³=0 and

    E_i(t)=1+tX_i+t²X_i²/2

has integral operator coefficients, since X_i²=4(g_i−1)².
For integral t it equals g_i^(2t), including negative t.
In the next argument the same formulas apply to the four
θ-conjugates of each X_i.

The depth-three word on triple products uses 3·4³=192
letters, so its value on E_i(t) and E_i(−t) has degree
at most D=384. Let Y be any bracket monomial of weight
r≤D in the 96 conjugate logarithms. A group commutator
word in the curves E_i(t) has leading displacement
t^rY and uses at most 4^(r−1) letters. This follows by
induction, as bracketing words of lengths a and b uses
2(a+b) letters. Its quartic norm minus one has degree
at most N=8·4^(D−1) and vanishes at every integer t.
Newton interpolation at 0 through N implies that N!
kills every monomial coefficient, over any additive
coefficient group: each Newton denominator divides N!,
and the forward differences are integral combinations
of values. In particular N! kills the sum of the four
θ-images of Y.

For the rational step take the free associative algebra
on 96 letters, truncated above degree D. Let θ cycle
the four copies of each letter. Impose the cubes of the
letters and the sums of θ-images of all bracket
monomials of weights at most D. These are homogeneous
integer relations. In the rational quotient the Lie
algebra of the letters has zero fixed component and,
after adjoining i, derived length at most three by the
grading argument. The positive-degree ideal is
nilpotent, so exp and log there are finite, and the
BCH argument makes the depth-three word on triples of
these exponentials identically one. Equivalently every
coefficient of its displacement polynomial lies in
the rational relation ideal.

Here is an integer bound for clearing that ideal
membership. In the monomial basis the ideal is spanned
over ℚ by columns consisting of the indicated relations
multiplied on each side by single monomials, within the
degree cutoff. Their ℓ¹ norms are at most 2^(D+1).
The dimension is at most B=97^(D+1). Choose independent
columns spanning the ideal, and a square nonsingular
minor of those columns. Its absolute determinant C
is at most 2^((D+1)B) by Hadamard's inequality. By
Cramer's rule, C times any integral vector in the
rational ideal lies in the integral column span.

Multiplying the formal word displacement by 2^192
clears the denominators of its coefficients, because
each of its 192 factors has denominator at most two.
After substituting t=1/2, another factor 2^D clears
the evaluation. Thus 2^(192+D) times the evaluated
displacement is an integral vector in the rational
ideal. Evaluate its multiple by C on the actual
operators. Each cube vanishes and each norm-sum
relation is killed by N!, including after left and
right multiplication. The truncated multiplication
introduces no error here: the coefficient of t^d in
the formal displacement is homogeneous of degree d,
so the entire displacement and all the certificates
for it can be lifted degree by degree.

On actual operators the scaled evaluation agrees with
2^(192+D) times the displacement of the word on g_i.
This is an integer calculation: 4E_i(1/2)=4g_i and
4E_i(−1/2)=4g_i⁻¹ after expanding X_i, with the
denominators interpreted by the displayed integral
formulas. There are 192 factors, and 192+D is at
least twice this number. Consequently the word is
killed on 128A by N! C 2^(192+D).

Set S=N+(D+1)B+192+D. The 2-adic valuation of this
annihilator is at most S. As in the preceding
certificate, H^(4) acts trivially on 2^(S+7)A.
Its nilpotency class is at most ⌈(S+7)/2⌉, giving
the numerical derived-length bound

    4 + ⌈(S+7)/2⌉.

The bound applies to the full weak-congruence operator
actions and their duals. It does not assert a bound for
an arbitrary group admitting a near-full quartic fibre.

### A uniform density gap on abelian operator cosets

Let H be a finite operator group normalized by J, and
let K be an abelian, normal, θ-invariant subgroup of H,
where θ=Ad(J). No finiteness assumption on the underlying
module is needed. Fix S=TJ for T in H. On the coset KS
the operator norm has the form

    1 + kS + (kS)² + (kS)³ = Σ_(j=0)^3 χ_j(k) S^j,

where χ₀=1 and χ_j(k) is the product of the first j
conjugates of k by S. Every χ_j is a homomorphism into
the abelian group K, since S normalizes K. In particular
all the character values commute, even though S need
not commute with any of them.

For any finite group K and commuting invertible
operator-valued characters χ₁,…,χ_m of K, a function
f(k)=Σ_j χ_j(k) C_j either vanishes identically or has
support of density at least 2^(1−m). To see this,
for each a use the difference

    f(ka) − χ_m(a) f(k).

It has at most m−1 terms of the same kind, since the
character values commute, and its support has density
at most twice the support density of f. If the latter
is less than 2^(1−m), induction makes all these
differences zero. Then f(k)=χ_m(k)f(1), so any nonzero
value forces full support. The case m=1 follows from
invertibility. This proof works in every characteristic
and permits arbitrary operators C_j on the right.

It follows that any KS with more than seven eighths of
its operator norms zero has every norm zero. If the
exceptional fraction in H is ε, the fraction of K-cosets
that are not full is at most 8ε. In particular one
obtains the full operator norm on H whenever ε is less
than 1/(8[H:K]). This also gives full cosets in the
unbounded-index case, where it leaves open how to
control the remaining cosets. The argument is for the
operator sum associated to an exact quartic splitting
coset and does not require the operators in K to be
unipotent.

### A near-full quartic coset in an arbitrary metabelian extension

Let P be finite, let j normalize P with j⁴=1, and
suppose (pj)⁴=1 on more than 15/16 of P. If P has
a j-invariant abelian normal subgroup A with P/A
abelian, then (pj)¹⁶=1 for every p in P. This includes
every metabelian P by taking A=P′, with no splitting
assumption on the extension.

Indeed the quartic norm on P/A is a homomorphism,
since P/A is abelian. More than half the quotient
passes the norm test, so every element does. For a
fixed p, put s=pj and write S=Ad(s)|_A. In additive
notation on A one has

    (a s)⁴ = (1+S+S²+S³)a + s⁴,

where s⁴ belongs to A by the quotient conclusion.
If the linear operator in parentheses is nonzero,
at most half of the a-fibre can solve the equation.
Thus the fraction of p for which this operator is
nonzero is at most twice the original exceptional
fraction, strictly less than 1/8. The image of P
acting on A is abelian because A itself acts
trivially. Its elements have equal-size preimages
in P. The abelian operator-coset gap therefore
makes the operator sum zero for all p.

Now s fixes s⁴ by conjugation. Applying the zero
operator sum to s⁴ in A gives 4s⁴=0 in additive
notation, so s¹⁶=1. In particular every quartic
norm is already trivial modulo A[4]. This proof
also works if the quotient is known separately to
have the full quartic splitting identity and the
action image has a θ-invariant abelian normal
subgroup of index m, provided the exceptional
fraction in P is less than 1/(16m).

The statement for an actual coset can be normalized
at any good representative j, so the order-four
hypothesis on j is automatic there. The conclusion
bounds the power on the entire coset. It leaves
open the corresponding step for general untethered
quartic equations and for unbounded-index nonabelian
operator images.

### A density gap for signed twisted words on metabelian groups

Let P be a finite metabelian group, let φ₁,…,φ_d
be endomorphisms of P, and choose signs ε_j in {1,−1}.
A fibre of the word φ₁(p)^ε₁⋯φ_d(p)^ε_d of density
greater than 1−2^(−d) is the whole group. For
independently twisted quartics the threshold is 15/16.

For a direct affine embedding put A=P′, H=P/A and
choose a section r:H→P taking 1 to 1. On the
abelian group B of functions H→A let ρ(h) act by
right shift by h. Then

    β(p)(x)=r(x)p r(x p̄)⁻¹

satisfies β(pq)=β(p)+ρ(p̄)β(q). The pair
(p̄,β(p)) gives an injective homomorphism to
B ⋊ H, with β(p)(1)=p when p̄=1.

Write χ_j(p)=ρ(φ₁(p)̄^ε₁⋯φ_j(p)̄^ε_j), with χ₀=1.
These are commuting invertible operator characters
because H is abelian. Write β_j=β∘φ_j. The translation
component of the word is the sum of f_j, where

    ε_j=+1: f_j(p)= χ_(j−1)(p) β_j(p),
    ε_j=−1: f_j(p)= −χ_j(p) β_j(p).

The cocycle identity and the sign give, respectively,

    f_j(pa)=χ_(j−1)(a) f_j(p)
             +χ_j(p)χ_(j−1)(a)β_j(a),

    f_j(pa)=χ_j(a) f_j(p)
             −χ_(j−1)(p)χ_j(a)β_j(a).

Thus each weighted cocycle f_j has one endpoint
character multiplying its value and the other
endpoint character in the pure correction term.
Use the path with vertices 0 through d and orient
edge j from the correction endpoint towards the
multiplying endpoint. A path with any orientation
has a topological ordering. At the level of vertex
i in that order, add all pure terms χ_i(p)v for
v in B, and all f_j having multiplying endpoint i,
with coefficients in the commutative ring of shifts.
All their correction terms belong to earlier levels.
Also every level is invariant under the shifts on
values, so terms from earlier levels remain there
when taking a difference.

For every F in the level of vertex i and every a,
F(pa)−χ_i(a)F(p) therefore belongs to the previous
level. A function in level l either vanishes
identically or has support of density at least
2^(1−l). Indeed, below that density every twisted
difference has too small a support for the previous
level, so all those differences vanish by induction.
The homogeneous difference equation then gives
F(a)=χ_i(a)F(1), implying full support if F is
nonzero. At level one the same argument applies
with all differences in the zero space.

The target discrepancy Σ_j f_j(p)−β(b) lies in the
last of the d+1 levels, since its constant term is
pure of character χ₀. Hence it vanishes everywhere
if the original fibre exceeds the stated threshold.
The H-component separately equals b̄ everywhere
because it is a homomorphism with a fibre of density
greater than one half. The embedding completes the
proof. Coefficients normalizing P can be collected
into conjugation twists and a final constant, so the
same result holds for one-variable equations on a
coset of a normal metabelian subgroup. Neither its
size nor its nilpotency class enters the bound.

### A density gap for bounded-rank noncommutative operator actions

Let A be a finite abelian p-group generated by at most
r elements, and let G be a finite group. Write R=End(A)
as an additive group, generated by at most r² elements
by the cyclic decomposition of A. For each of finitely
many terms take an ordered product of k operator-valued
homomorphisms from G to Aut(A), their pointwise inverses,
and any fixed operators inserted between them. The
support of a sum of such terms, if nonempty, has density
at least 1/M, where M is the sum of r^(2k) over the
terms, counting a constant as one. In particular the
quartic operator norm has gap at least 1/M with

    M = 1+r²+r⁴+r⁶.

Here is the translation argument, which allows mixed
exponents and does not assume the images commute. A
term with k variable factors is an additive linear
image of the tensor of those k factors in R^⊗k over ℤ.
For each a in G, replacing p by pa replaces each tensor
factor by right multiplication by a fixed unit for
a positive factor, and left multiplication by a fixed
unit for an inverse factor. These are additive
linear maps over ℤ. Take the direct sum U of the tensor
groups for all terms, with a cyclic group of the
appropriate exponent for each constant. The sum of
terms is f(p)=L(v(p)) for an additive map L:U→R and
a source tensor tuple v(p). Every right translate of f
is then of the form p↦L_a(v(p)) for an additive map
L_a:U→R. For the norm 1+TJ+(TJ)²+(TJ)³, take
k=0,1,2,3 and put the J factors into the output maps.

Choose a cyclic coordinate of R in which f is nonzero.
All coordinate functions of translates now lie in the
image of Hom(U,ℤ/p^nℤ) for the corresponding coordinate
exponent. The latter additive group has generator
rank at most M, as does any of its subgroups or
quotients. Take the subgroup generated by the
translated coordinate functions. All of its values
lie in p^sℤ/p^nℤ, where s is the minimum valuation
attained by f on the chosen coordinate. Reduce the
values modulo p^(s+1). The resulting nonzero function
and all of its translates span a vector space over
𝔽_p of dimension at most M. A basis of translates
has supports whose union is all of G: every point is
in the support of some translate of a nonzero
function, and basis vectors vanishing there would
force the whole span to vanish there. So the support
density of the reduced function, and hence of f,
is at least 1/M.

For a quartic coset Pj and a j-invariant abelian
normal p-subgroup A of rank at most r, suppose the
quotient coset in P/A already has exponent dividing
four. If fewer than 1/(2M) of Pj fail the fourth-power
test, the operator norm on A vanishes everywhere:
each nonzero operator sum causes at least half the
corresponding A-fibre to fail, whereas the norm
gap on the conjugation image is 1/M. It follows
that all fourth powers lie in A[4], by applying
the zero operator sum to the fourth power itself.
Thus the whole coset has exponent dividing sixteen.
This step permits a nonabelian conjugation image of
arbitrary order and index. Its threshold depends on
the rank of A and still requires the separate
quotient hypothesis.

### Removing the rank bound on the whole section by normal generation

Let P be finite and let W(p)=φ₁(p)^ε₁⋯φ_d(p)^ε_d
for endomorphisms of P and signs ε_j. Let A be a
normal abelian p-subgroup of rank at most r, preserved
by each φ_j. On an A-coset the word satisfies

    W(ap) = (L(p)a) W(p),

where the parenthesized expression uses additive
notation for the value in A. To obtain L(p), write
q_j=φ_j(p)^ε_j and let T_j(p) be the action of q_j
on A. A positive term contributes
T₁(p)⋯T_(j−1)(p) φ_j|_A to L(p). A negative term
contributes −T₁(p)⋯T_j(p) φ_j|_A, since inverting
φ_j(a)φ_j(p) moves the inverse of φ_j(a) past q_j.
Normality and commutativity of A allow the collected
displacements to be added.

Each T_j is an operator-valued homomorphism or its
pointwise inverse, so the preceding translation
bound applies to L. Its nonzero support, if nonempty,
has density at least 1/M for M=d r^(2d) with r≥1.
For positive words one can use the smaller
M=Σ_(j=0)^(d−1) r^(2j). If W(p)=b on more than
1−1/(2M) of P, then L is identically zero:
on any A-coset with nonzero L, at least half the
points fail the test, and L is constant along each
A-coset since the φ_j(a) act trivially on A. This
proves W is constant on every A-coset, even where
it does not take the target value.

The same threshold works simultaneously for every
normal abelian subgroup of bounded rank preserved by
the endomorphisms. The word is then invariant under
left multiplication by their generated subgroup.
If these subgroups generate P, the fibre is the
whole group. The number of subgroups and the rank
of P do not enter the threshold. In particular
this applies to a coset of a normal subgroup
generated by bounded-rank abelian subgroups that
are normal in the ambient group, by collecting
the coefficients into conjugation twists. It
also passes to a group separated by such quotients
when all kernels are invariant under the twists:
each quotient has the whole fibre, so each word
value equals the target in every quotient.

For a positive quartic the threshold is
1−1/(2(1+r²+r⁴+r⁶)). This gives an exact fibre
statement with independent twists and no prior
quotient exponent bound, at the cost of the
normal-generation hypothesis.

### Powerful groups need not be generated by abelian normal subgroups

Take P=1+4M₂(ℤ/256ℤ). This is a finite powerful
2-group. Commutators lie in 1+16M₂, and fourth
powers fill that subgroup: modulo 256,

    (1+4A)⁴ = 1+16(A+6A²).

The map A↦A+6A² modulo 16 is bijective. It is the
identity modulo two, and changing a lift by 2^j B
changes its value by 2^j B modulo 2^(j+1).
This proves bijectivity one binary digit at a time.

An element a of any abelian normal subgroup has
[[x,a],a]=1 for every x in P. For a=1+4A and
x=1+4X, expanding the two commutators gives

    [[x,a],a] = 1+64[[X,A],A]  mod 256,

using the bracket of matrices on the right. Thus
[[X,A],A] vanishes modulo four for every X. Modulo
two the condition says that A² is scalar, since the
double bracket equals [X,A²] there. If A is nonscalar
modulo two, Cayley–Hamilton forces trace zero and
A=cI+N modulo two for a nonzero square-zero N.
After a lifted change of basis, N is E₁₂, so the
entry b=A₁₂ is odd. Take X=E₂₁. The (1,2) entry
of [[X,A],A] is −2b², which is nonzero modulo four.
Hence every a in an abelian normal subgroup has A
scalar modulo two.

The homomorphism P→M₂(𝔽₂) sending 1+4A to A mod 2
therefore sends the subgroup generated by all abelian
normal subgroups into the scalars, while it sends P
onto the full matrix space. This excludes normal
generation even without a bound on the subgroup
ranks. A direct check on the 256 matrix classes
modulo four, using the four matrix units for X,
also gives exactly the 32 classes scalar modulo two
as solutions to the necessary double-bracket test.

This example addresses the powerful hypothesis
alone. It does not impose a frequent quartic
identity or exclude the use of quotients that
satisfy the normal-generation condition.

### Three normal-generation quotients separate the matrix example

Although P=1+4M₂(ℤ/256ℤ) is not generated by abelian
normal subgroups, it embeds into a product of three
quotients that are. The kernels are central and have
order 16. Here is a certificate, with a matrix written
as a row-major tuple and all entries taken modulo four.

| Additive generators of K | Lifts A generating P modulo squares |
| --- | --- |
| (0,0,1,0), (0,1,0,0) | (0,0,0,1), (0,0,1,0), (0,1,0,0), (1,0,0,0) |
| (0,0,1,0), (1,1,0,3) | (0,0,1,0), (0,0,1,1), (0,1,1,2), (1,0,0,1) |
| (0,1,0,0), (1,0,1,3) | (0,1,0,0), (0,1,0,1), (0,1,1,2), (1,0,0,1) |

For a row take the kernel 1+64K. It is central since
64·4=0 modulo 256, and the multiplication at that
depth is addition on K. For each of the four A lifts,
the four tests [[X,A],A] for matrix units X lie in
that row's K. This verifies the double-commutator
condition on the image of 1+4A in the quotient.
An element with that condition commutes with every
conjugate of itself, since [x,a] commutes with a.
Conjugating this statement shows its conjugates
commute pairwise, so its normal closure is abelian.

The four A reductions in each row span M₂(𝔽₂).
They generate P modulo its Frattini subgroup:
squares fill 1+8M₂, as the square formula is
1+8(A+2A²) and the lift argument above works
modulo 32 with 2 in place of 6. The four images
therefore generate each quotient, each with
abelian normal closure. The triple kernel
intersection is trivial. Inside the first K the
diagonal entries are zero; the second then forces
the upper off-diagonal entry zero and the third
forces the lower one zero. Thus these three
quotients separate every element of P.

The finite checks in the table consist of 48
double brackets and three span tests. The
quotient construction resolves this particular
example, leaving open the analogous separation
for higher modulus and general powerful sections.

### A class obstruction to separation at higher matrix moduli

If a finite p-group Q is generated by abelian normal
subgroups and can be generated by d elements, then
its nilpotency class is at most d. Indeed, choose a
basis of Q/Φ(Q) from the images of elements of those
subgroups. The at most d abelian normal subgroups
containing the selected representatives already
generate Q, and their product is Q.

For abelian normal factors B₁,…,B_d, define F_k to
be the product of the intersections of k distinct
factors. For a given such intersection and a factor
B_i already in it their commutator is one. For a
new index i the commutator belongs to the intersection
with B_i as well, since all factors are normal.
The product commutator identities therefore give
[F_k,Q]≤F_(k+1), with F₁=Q and F_(d+1)=1.
Consequently any d-generated finite p-group that
is separated by quotients of this type also has
class at most d, as the (d+1)-st lower central
subgroup maps trivially into each quotient.

Now put P_n=1+4M₂(ℤ/2^nℤ). The square and fourth
power formulas at every n have the form

    (1+4A)² = 1+8(A+2A²),
    (1+4A)⁴ = 1+16(A+6A²+16A³+16A⁴).

The parenthesized maps lift bijectively one binary
digit at a time as before. Thus P_n is powerful and
has four Frattini generators for n≥3. But with
h=diag(5,1) and u(t)=1+tE₁₂, direct conjugation gives
[h,u(t)]=u(4t). Starting at u(4) and using four
commutators with h yields u(4⁵) in γ₅(P_n), nontrivial
for n≥11. Every quotient of P_n generated by abelian
normal subgroups kills this same element, so no
family of them separates P_n for n≥11. This rules
out the higher-modulus separation route regardless
of the permitted ranks of the abelian normal factors.

The bounded-rank operator proof is still available
directly on this family. The inclusion of P_n into
the units of M₂(ℤ/2^nℤ) is faithful, and the additive
ring has rank four. Applying the tensor support
argument to one product of four twisted factors
and its constant target gives the gap 1/(4⁴+1),
independently of n and also for signed factors.
Thus failure of separation here leaves a uniform
quartic fibre gap by a different argument.

### No rank-free density gap for arbitrary powerful endomorphism quartics

For every m≥2 there is a finite powerful 2-group P
and a product of four endomorphisms of P whose
identity fibre has density exactly 1−2^(−m) and
is proper. The endomorphisms here need not be
automorphisms, so this is a limitation of that
broader approach, with conjugation twists still
to be treated separately.

Put L=2^m−2 and n=2(L+2)+1. In a free module over
ℤ/2^nℤ with basis e₀,…,e_L,e_* let X send e_i to
e_(i+1) for i<L, killing e_L and e_*. Let S
send e_L to e_* and kill the other basis vectors.
In the affine group let a have linear part T=1+4X
and zero translation, and let s have linear part
1+4S and zero translation. Let B be translation
by 4e₀, and put b=a⁻¹B. Homogeneous-coordinate
matrices place all these elements in
G=1+4M_(L+3)(ℤ/2^nℤ), which is powerful by the
same fourth-power and lifting argument as for
the two-by-two matrix family.

For t≥0, F(t)=a^t b^t is translation by

    v(t)=4 Σ_(j=0)^(t−1) T^j e₀.

Indeed F(t+1)=a F(t) a⁻¹ B. The e_L coefficient
of v(t) is 4^(L+1) binom(t,L+1), by the binomial
expansion of T^j and summing consecutive binomial
coefficients. The quartic word in powers

    a^t b^t (s b⁻¹ s⁻¹)^t (s a⁻¹ s⁻¹)^t

is F(t)(sF(t)s⁻¹)⁻¹. It is translation by
−4^(L+2) binom(t,L+1)e_*. This is nonzero
exactly when binom(t,2^m−1) is odd. Over 𝔽₂,
the factorization of (1+z)^t by the binary
digits of t shows this occurs precisely for
t≡−1 modulo 2^m.

Finally set P=C_(2^n) × G, a powerful group.
Each of the four factors is an endomorphism of
P, obtained by projecting onto C_(2^n), then
taking powers of its specified element of G
and including back into P. The powers are
well-defined because squaring an element of
1+2^jM with j≥2 increases the congruence depth
by at least one, so every element of G is killed
by the exponent 2^n. The cyclic coordinate is
uniform, and gives exactly the claimed density.

This example also gives arbitrarily sparse
exceptional sets on the cyclic progressions
of a quartic product of powers in a powerful
target. Arguments that complete such
progressions by density alone need additional
constraints on the four factors.

### The sparse endomorphism example has derived length three

The counterexample can be taken soluble of derived
length exactly three. Retain the preceding module,
and let U have basis e₀,…,e_L so V=U⊕Re_*.
Inside the linear group use H generated by T and
all row shears 1+4S_f, where S_f sends u in U to
f(u)e_* and kills e_*, for f in Hom_R(U,R).
The row shears form an abelian normal subgroup and
H modulo it is cyclic. Now take G₀=(4V)⋊H,
where 4V acts by translations. This contains all
four operators from the sparse quartic construction.

The group G₀ is powerful. The commutators of T
with row shears are row shears with row divisible
by 16: conjugation replaces f by f∘T⁻¹ and
T⁻¹−1 is divisible by four. All commutators of
translations with linear parts are translations
in 16V. Both types of commutator belong to the
fourth-power subgroup, since fourth powers in
the row subgroup and translation subgroup are
exactly their fourth multiples. In the quotient
by the fourth-power subgroup the generators
therefore commute. The cyclic factor used for
the endomorphism domain leaves C_(2^n) × G₀
powerful as well.

The abelian translation subgroup and metabelian
linear quotient give derived length at most three.
For the opposite inequality, G₀′ contains
translation by 16e₁, by commuting T with translation
by 4e₀. It also contains a row shear sending
e₁ to −16e_* in its displacement: use the
commutator of T with 1+4S_f, taking f to be the
e₂ coordinate. Indeed
(T⁻¹−1)e₁=−4e₂ modulo terms in later coordinates.
The commutator of this shear with translation
by 16e₁ is translation by −256e_*, which is
nonzero for the chosen n≥9. Hence G₀″ is nontrivial.

Using G₀ in place of G does not change the fibre
density 1−2^(−m). Together with the metabelian
density gap, this locates the first derived
length at which the uniform statement for
arbitrary endomorphisms can fail. The construction
still uses endomorphisms factoring through a
cyclic quotient and leaves conjugation twists open.

### A sparse signed quartic with inner twists on the whole group

The corresponding density gap fails even for inner
automorphisms when signs are allowed. Use the same
construction of G₀, but take L=2^m−1 and
n=2(L+2)+1. Denote by B translation by 4e₀, and
let s have linear part 1+4S where S(e_L)=e_* and
S kills the other basis vectors. Both B and s
belong to G₀. Consider the group word

    W(x) = [x,B] s[x,B]⁻¹s⁻¹
         = x (B x B⁻¹)⁻¹ ((sB)x(sB)⁻¹) (sxs⁻¹)⁻¹,

with [x,B]=xBx⁻¹B⁻¹. This is a product of four
inner twists with signs +,−,+,− on all of G₀.

For x uniform in G₀, its linear part has a uniform
cyclic coordinate T^t modulo the row shears.
The order of T is divisible by 2^(n−2) because the
e₁ coordinate of T^t e₀ is 4t. In particular
t is uniform modulo 2^m. The commutator [x,B]
is translation by the linear action of x on 4e₀
minus 4e₀. Its e_L coordinate is independent
of both the row shear and the translation of x,
and equals 4^(L+1) binom(t,L). Conjugating this
translation by s adds 4 times that coordinate
in the e_* direction. Thus W(x) is translation by

    −4^(L+2) binom(t,L)e_*.

Since L=2^m−1, precisely one residue of t modulo
2^m gives a nonzero translation. Therefore the
identity fibre on the whole powerful group
again has density 1−2^(−m).

The signs matter here. A positive quartic using
inner twists projects to the fourth-power map
in the abelianization. A fibre of density
greater than one half would force that entire
abelianization to have exponent dividing four.
This G₀ has a cyclic quotient of order divisible
by 2^(n−2), whereas the signed word projects to
the identity. The construction therefore does
not supply a counterexample for positive quartics.

### A sharp density gap for positive inner quartics on powerful 2-groups

Let P be a finite powerful 2-group and let W(x)
be a product of four inner conjugates of x, with
all conjugating elements in P. If a fibre has
density greater than 3/4, it is the whole group.
Moreover P then has exponent dividing eight.
The threshold 3/4 is attained by a proper fibre.

First suppose P has class at most two. If the
conjugating elements have product c, centrality
of commutators gives W(x)=x⁴[c,x], with
[c,x]=cxc⁻¹x⁻¹. For fixed h, its right difference
W(xh)W(x)⁻¹ is the constant W(h) times the
homomorphism x↦[h,x]^6. If the original fibre
has density greater than 3/4, any such difference
equals one on more than half of P by intersecting
the fibre and its translate. A coset of the
kernel of a homomorphism cannot have such
density unless it is all of P. Thus all the
differences are one, and W is identically one
by W(1)=1. It also follows that [h,x]^6=1, so
the commutators in this 2-group have order
dividing two. Since x⁴=[c,x]⁻¹, every x⁸=1.

For arbitrary powerful P use the standard power
structure: [P⁴,P]≤P¹⁶ and (P⁸)²=P¹⁶. Therefore
P/P¹⁶ has class at most two, and its induced fibre
has at least the original density. The class-two
result gives P⁸≤P¹⁶, so P⁸=(P⁸)². A nontrivial
finite 2-group cannot equal its square subgroup.
Hence P⁸=1, the original group has class at most
two, and the same argument gives the full fibre.
[Lubotzky–Mann power structure for powerful groups](https://seminariomatematico.polito.it/rendiconti/67-1/109.pdf#page=2)
[Lower central bounds for powerful 2-groups](https://mat.unb.br/images/smat/repositorio/2021_08_13/Tese-Nathalia-Nogueira.pdf#page=34)

For sharpness take C₁₆⋊C₄ with generators a,c and
c a c⁻¹=a^(−3). This has class two and is powerful,
since its commutator subgroup is generated by a⁴.
Take W(x)=x³(cxc⁻¹). On x=a^i c^j, the class-two
power formula gives W(x)=a^(8ij). Its identity
fibre has density 3/4, since it fails exactly when
both i and j are odd. This shows why the strict
threshold is needed.

This argument covers coefficients from P after
collecting a positive equation. On a normal
powerful section where the coefficients only
normalize that section, the induced twists can
be outer. The class-two collection formula above
then need not hold on the section.

### Positive quartics that are inner modulo a central or deep subgroup

Let P be a finite powerful 2-group and
W(x)=φ₁(x)φ₂(x)φ₃(x)φ₄(x) for automorphisms of P.
Suppose there is a central subgroup Z preserved by
these automorphisms, with each φ_i inducing an inner
automorphism on P/Z. A fibre of density greater than
7/8 is the whole group. The resulting P has class
at most three and P/Z has exponent dividing eight.

Indeed the induced fibre in P/Z has at least the
original density. Apply the positive inner theorem
there to obtain P⁸≤Z. The powerful commutator
bounds then give γ₃(P)≤P¹⁶≤Z, so γ₄(P)=1.
Use the nilpotent section density argument above
with class three. It applies to the product of the
four automorphisms into P itself and makes the
original fibre full. Since W(1)=1, its target was one.
This includes outer central automorphisms and does
not bound the exponent of the center.

There is also an extension of the sharp 3/4 gap
when each φ_i is inner modulo P⁸. Work first
in Q=P/P¹⁶. It has class at most two and Q⁸ is
central of exponent at most two. The induced
automorphism φ_i on Q differs from conjugation by
a lift c_i by a homomorphism η_i:Q→Q⁸. In fact
η_i(x)=φ_i(x)(c_i x c_i⁻¹)⁻¹, and multiplying
two inputs verifies multiplicativity by centrality.
With c the product of the c_i and η the product
of the η_i, the word on Q is x⁴[c,x]η(x).
The same difference computation as in the
inner case makes any fibre above 3/4 full and
forces every [h,x]^6=1. Hence commutators have
order at most two, and x⁴=[c,x]⁻¹η(x)⁻¹ has
order at most two too. Thus Q has exponent
dividing eight, so P⁸=P¹⁶=(P⁸)² forces P⁸=1.
The original φ_i are consequently inner on P,
and the sharp inner result completes the proof.

These arguments allow two forms of outer action.
An arbitrary action on the first few power layers
can still escape both hypotheses.

### Near-full shifted quartics with bounded squared action

Let P be a finite powerful 2-group and j normalize P
with j⁴=1. Suppose more than 3/4 of the coset Pj
satisfies the fourth-power test. Write θ=Ad(j)|_P.
If θ² is trivial, then P′ has exponent dividing
four and the whole coset satisfies the eighth-power
identity. More generally, suppose all displacements
x⁻¹θ²(x) have order dividing 2^k, for k≥1.
Then P′ has exponent dividing 2^(k+3).

For the general argument let N=Ω_k(P), and use
N=1 in the involutory case. The induced action
on P/N is involutory. For every good x the quartic
splitting product xθ(x)θ²(x)θ³(x) is one, so
the image of xθ(x) is an involution or one in
P/N. Set K/N=Ω₁(P/N). In P/K the induced action
inverts more than 3/4 of the elements, by the
equal sizes of the fibres of the quotient map.

An automorphism inverting a set I of density
greater than 3/4 in a finite group inverts the
whole group. For each x in I, more than half of
the y satisfy y and xy in I. For these y the
automorphism identity forces xy=yx, so x has
a centralizer of index less than two and is
central. Then I lies in the center and is a
subgroup, hence must be the whole group. In
particular the group is abelian.

Thus P/K is abelian and xθ(x) lies in K for
every x. The omega bound for powerful 2-groups
gives exponent at most four for K/N, and at most
2^(k+1) for N in the bounded-displacement case.
It follows that P′≤K has the asserted exponent.
When θ is involutory, K itself has exponent at
most four, and (xj)⁴=(xθ(x))² gives (xj)⁸=1.
[Powerful 2-group omega bound, Corollary 2](https://arxiv.org/pdf/1108.0521)

In particular, when j² belongs to P, the
bounded-displacement hypothesis holds with k=1:
j² has order at most two and the commutator
order bound applies. Moreover j² lies in N, so
(xj)²=xθ(x)j² lies in K for every x. In that case
P′ has exponent dividing sixteen and the whole
coset satisfies the thirty-second-power identity.
For the density-band method the bound on P′
already gives the needed descent across such a
section by raising the positive cover operator
to the corresponding bounded power. This leaves
order-four actions with unbounded squared
displacement outside the argument.

### Full shifted quartic fibres from the bounded-exponent step

The bounded-exponent argument also upgrades the
original fourth-power test to a full identity at
a uniform density. In a finite powerful 2-group P
each lower central term is powerfully embedded,
so [γ_i(P),P]≤γ_i(P)⁴. These terms are themselves
powerful, and their fourth-power subgroup is the
set of fourth powers. If P′ has exponent dividing
2^e, successive lower central terms reduce the
exponent bound by two binary powers each time.
Hence P has class at most 1+⌈e/2⌉.
[Abdollahi and Traustason, powerful lower central terms](https://paperzz.com/doc/6973354/on-locally-finite-p-groups-satisfying-an-engel-condition)

In particular, for a shifted quartic (xj)⁴=1
with θ=Ad(j)|_P involutory and density greater
than 3/4, the preceding result gives exponent
at most four for P′, so P has class at most
two. The class-two fibre gap applies to the
product of the four θ-twists and yields
(xj)⁴=1 for every x. When j² lies in P instead,
the preceding exponent bound on P′ is sixteen,
so the class bound is three. A fibre above
7/8 is then full in this case as well.

More generally, if squared displacements have
order at most 2^k with k≥1, the preceding bound
e=k+3 gives class at most c=1+⌈(k+3)/2⌉ once
the density exceeds 3/4. The class-c fibre
gap therefore gives the full identity for
density greater than 1−2^(−c).

The bound can be imposed after quotienting by
an invariant subgroup in the upper central
series. If Z is θ-invariant, Z≤Z_l(P), and
the action on P/Z is involutory, apply the
first exponent argument on P/Z. Once the
density exceeds 3/4 the quotient has class
at most two. Hence P has class at most l+2,
and the fourth-power fibre is full if its
density exceeds 1−2^(−(l+2)). In particular
central squared displacements need no order
bound for the threshold 7/8 to suffice.

### Inner squared actions and the derived part of their displacement

The case where θ² is inner does not require the
representative of that inner automorphism to have
bounded order. Write θ²=Ad(y) with y in P.
Since θ⁴=1, y² is central, and the image of y in
P/Z(P) has order at most two. The commutator
order bound for powerful 2-groups therefore makes
every squared displacement in P/Z(P) have order
at most two. If the original quartic fibre has
density above 3/4, the quotient argument above
gives class at most three for P/Z(P), hence
class at most four for P. A density above 15/16
then makes the original fibre full. More
generally, if θ² is inner on P/Z_l(P), the same
argument there gives class at most l+4 for P and
a full fibre above 1−2^(−(l+4)).

For a separate weakening of bounded displacement,
let D be the normal θ-invariant subgroup generated
by all x⁻¹θ²(x). The action is involutory on P/D.
Thus density above 3/4 makes P/D have class at
most two. In particular

    γ₃(P) ≤ D ∩ P′.

It is enough to bound this intersection rather than
all of D. If D∩P′ has exponent dividing 2^e, then
γ₃(P) has that exponent, and powerful embedding of
the lower central terms gives class at most
2+⌈e/2⌉ for P. The corresponding class gap makes
the fibre full above 1−2^(−(2+⌈e/2⌉)).
Likewise D∩P′≤Z_l(P) suffices for class at most
l+2 and the same threshold with l+2 in the
exponent. These hypotheses allow unbounded
displacements in the abelianization.

Even when D∩P′ has bounded derived length instead
of bounded exponent or central depth, there is a
descent result. The quotient P′/(D∩P′) is abelian,
so if D∩P′ has derived length at most d, then
P has derived length at most d+2. This gives
d+2 iterations of the positive cover operator
on that section. It does not by itself give a
quartic fibre gap for sections of unbounded class.

### The derived squared displacement can have unbounded central depth

Full quartic splitting does not put D∩P′ at bounded
upper-central depth, even for metabelian powerful
2-groups. Here D is the normal subgroup generated
by the squared displacements. Let R=(ℤ/2^nℤ)[i]
with i²=−1, let A be the additive group of R[z]/(z^m),
and let T act on A by multiplication by 1+4z.
Write H=⟨T⟩ and P=A⋊H. This is a powerful 2-group:
its commutator subgroup is (T−1)A=4zA, which
lies in the fourth powers of A.

The substitution z↦−z/(1+4z) defines an
R-linear involution B on A. It sends 1+4z to
its inverse, so BTB⁻¹=T⁻¹. Put J=iB. Then
J²=−1 and JTJ⁻¹=T⁻¹. The automorphism θ acting
by J on A and inversion on H has order four.
The H-component of its quartic norm on (v,T^t)
is trivial. Its A-component is the linear norm
of T^tJ applied to v, which is zero because
(T^tJ)²=−1. Thus the full quartic identity holds.

The square θ² is negation on A and the identity
on H. The displacement subgroup is exactly 2A:
displacements of translations give every element
of 2A and θ² is trivial on P/2A. In particular
P′=4zA lies in D. The element 4z in D∩P′ has
order 2^(n−2). Its successive commutators with T,
up to the commutator convention, are obtained
by repeated application of T−1. After l such
applications the result is 4^(l+1)z^(l+1).
This is nonzero whenever m>l+1 and n>2(l+1).
Therefore no fixed upper-central depth contains
D∩P′ throughout the family, and that intersection
also has unbounded exponent.

The intersection is abelian in this example.
Thus the obstruction distinguishes bounded
derived length from the stronger exponent
and upper-central hypotheses used in the
near-full fibre arguments.

### A density dichotomy along a uniform pro-2 lift

Let U be a uniform pro-2 group and θ an automorphism
of order dividing four. Write L=log(U) and let
ρ_n be the identity-fibre density of the quartic
norm in U/U^(2^n). Then exactly one of the following
holds:

- θ has no fixed vectors on ℚ₂⊗L. The norm is
  identically one on U and every ρ_n is one.
- θ has a nonzero fixed vector on ℚ₂⊗L. The
  numbers ρ_n decrease to zero.

For the first case consider the analytic map
u↦uθ(u)⁻¹ in logarithmic coordinates. Its derivative
at the identity is 1−θ, which is invertible over
ℚ₂. The inverse function theorem gives an open
neighborhood of the identity in its image.
Every element uθ(u)⁻¹ has trivial quartic norm
by telescoping. For any X in L, the logarithm of
the norm of exp(tX) is a convergent power series
on ℤ₂, by the uniform BCH denominator estimate
above. It vanishes for all sufficiently small t,
so by the one-variable identity theorem it is
zero at t=1 as well. This gives the full norm
on U, and the direct graded Lie calculation
above then bounds the derived length by three.
[p-Adic inverse function theorem](https://www.math.uni-bonn.de/people/huybrech/Magni.pdf#page=11)
[Strassmann's theorem](https://www.math.utoronto.ca/~ila/ANTBook.pdf#page=135)

In the second case a nonzero fixed X can be scaled
into L. The norm of exp(X) is exp(4X), nontrivial.
At least one coordinate of the logarithm of the
norm is therefore a nonzero restricted power
series on the full lattice. Its zero set has
measure zero. To see the multivariable assertion,
expand in the last variable and pick one nonzero
coefficient series in the other variables. By
induction that coefficient is nonzero off a null
set; there the one-variable series has finitely
many zeros by Strassmann. Apply Fubini. Additive
Haar measure on L agrees with the pushforward of
Haar measure on U because the logarithm identifies
power-subgroup cosets with cosets of 2^n L.
Finally ρ_n is the Haar measure of a nested
sequence of clopen tests whose intersection is
the exact norm fibre, so it decreases to zero.

Thus positive density bounded away from zero at
arbitrarily deep quotients of one fixed lift is
enough for full splitting and bounded descent
on all its quotients. The argument supplies no
uniform depth threshold across varying lifts.

### A uniform shallow threshold for exact uniform lifts

The lift dichotomy has a rank-independent finite
threshold in the near-full regime. Let θ have order
dividing four on uniform U as above. If the quartic
norm fibre exceeds 3/4 at any level U/U^(2^n)
with n≥3, then the norm is already identically
one on U. In particular every quotient of U has
derived length at most four.

To prove this, project the fibre to U/U⁸. That
quotient has class at most two by the powerful
commutator bounds. The projected norm is a product
of homomorphisms on the quotient, so the class-two
density gap makes it identically one. If the fixed
space in ℚ₂⊗L were nonzero, its intersection
with L would contain a primitive vector X:
divide a fixed integral vector by its largest
power of two in L, preserving fixedness because
L is torsion-free. The norm on exp(X) is exp(4X),
nontrivial modulo U⁸ since 4X∉8L. This is a
contradiction. The fixed-free implication proved
above now gives the exact norm throughout U.

The same argument works for a lift whose action
has order dividing 2^r, with the corresponding
2^r-term norm. At level r+1 a primitive fixed
vector has nontrivial norm, and U/U^(2^(r+1))
has class at most c=⌈(r+1)/2⌉, since
γ_(c+1)(U) lies in U^(4^c). Thus density above
1−2^(−c) at any level at least r+1 forces the
fixed space to be zero. The same inverse-function
and analytic continuation argument gives the
full norm on U. For the quartic case the depth
three is necessary: the trivial action on
ℤ₂ has full fourth-power fibre modulo four.

This verifies a uniform shallow threshold for
power quotients with the order-bounded action
lift. Supplying such a lift for arbitrary
finite powerful groups remains a separate issue.

### Near-full quartic norms through unequal-depth Lie kernels

Let U be uniform pro-2, with L=log(U) and an
automorphism θ of order dividing four. Let K be
a θ-invariant open normal subgroup whose logarithm
M is a ℤ₂-Lie ideal in L. If the norm fibre in
P=U/K has density greater than 7/8, then P⁶⁴ has
derived length at most three, and P itself has
derived length at most five. No common depth
condition on M is needed.

Project to U/(K U³²), which has class at most
three since γ₄(U)≤U⁶⁴. The class-three fibre
gap gives the full norm there. If L₀ denotes
the fixed lattice of θ, applying the norm to
exp(X) for X in L₀ gives

    4X ∈ M+32L.

Here logarithms identify cosets of U³² with
additive cosets of 32L, so the logarithm of
K U³² is M+32L. Apply the integral projector
sum N=1+θ+θ²+θ³, which maps L into L₀ and M
into M∩L₀. We obtain

    16L₀ ⊆ (M∩L₀)+32L₀.

In the finite additive quotient B=L₀/(M∩L₀)
this says 16B=32B. Repeated doubling forces
16B=0. Thus 16L₀ actually lies in M, including
when the fixed components have unequal depths.

Now repeat the external graded lattice construction
for the unequal-depth kernel, using D=16E in place
of D=4E. Equip E with the rescaled bracket [ , ]/4
and use the sum map σ. The grade-zero image of D
lies in M extended to ℤ₂[i]. Its full preimage in
D is a graded-kernel ideal in the following sense:
the preimage is an ideal because [σ(Y),σ(Z)]/4
lies in M extended to ℤ₂[i] whenever σ(Y) does and
Z is in D. Thus it contains the graded ideal
generated by grade zero, and the depth-three
graded Lie calculation makes σ(D^(3)) lie in
the extended M. The same integral BCH argument
applies since D is a bracket-closed lattice
for the rescaled bracket. The Fourier projectors
give σ(D)⊇64L, so the third group derived
subgroup of P⁶⁴ is trivial. Finally P/P⁶⁴
has class at most three and derived length at
most two, giving the bound of five for P.

This gives bounded descent even when the norm
in P has only a near-full fibre. It does not
require that the norm become full on P or U.

### Correcting an action lift whose fourth power is deep inner

A uniform lift need not initially have order four.
Suppose P=U/K with U uniform pro-2 and log(K) an
open Lie ideal, and suppose an ambient coefficient
j normalizing P has an action lift τ in Aut(U)
preserving K. Assume

    τ⁴ = Ad(g) for some g in U⁴.

Then a fourth-power fibre of density above 7/8 on
Pj still forces P to have derived length at most
six.

Indeed choose h in U with h⁴=g. Since τ commutes
with τ⁴, τ(g) and g have the same conjugation
action, so they agree modulo Z(U). The quotient
U/Z(U) has unique fourth roots: the logarithm of
the center is the center of the Lie lattice,
which is saturated, and the quotient lattice is
again powerful and torsion-free. Powers in its
BCH group are additive multiples. Thus τ(h) and h
agree modulo the center, and τ commutes with
Ad(h). The corrected lift

    θ = Ad(h⁻¹) τ

preserves K and has θ⁴=1.

On the finite section this changes the coset
representative to j₀=h̄⁻¹j, which leaves the coset
Pj unchanged. The good points are now the fibre
of the θ-norm with target j₀⁻⁴. This target need
not equal one in P. Nevertheless its projected
fibre in U/(K U³²) has density above 7/8 and is
therefore the whole quotient, by the class-three
density gap. Evaluation at the identity shows
the projected target is one. The unequal-depth
argument uses only this projected full norm, so
it gives derived length at most three for P⁶⁴
and at most five for P.

This permits a specified inner error in the
fourth power of the lifted action. It still
requires a lift on a uniform group with a
logarithmic Lie ideal kernel.

### Correcting a congruence error in the fourth power of a lift

The lift correction also works for sufficiently deep
fourth-power errors that are outer. Let U, L, K and M
be as in the unequal-depth result. Suppose a lift τ
preserves M and put A=τ⁴ as a linear automorphism
of L. Assume

    (A−1)L ⊆ 128L,     (A−1)M ⊆ 16M.

Then there is an order-dividing-four lift θ on U
preserving K and agreeing with τ modulo U³².
Consequently a quartic norm fibre for τ on U/K of
density above 7/8 still forces derived length at
most six. Only equivalence on the shallow projection
is needed here; the induced actions on U/K can differ.

Define F=(log A)/4 by the convergent operator
series. The displayed hypotheses give F(L)⊆32L
and F(M)⊆4M. Indeed for A−1 sending a lattice
into 2^a times itself, its k-th log term has
valuation at least ak−v₂(k) there. Hence the
matrix exponential R(t)=exp(tF) converges for
all t in ℤ₂, as a restricted power series. It
preserves L and M and is invertible, with
inverse R(−t).

To check that R(t) is a Lie automorphism, for
fixed X,Y expand the difference
[R(t)X,R(t)Y]−R(t)[X,Y] as a restricted power
series in t. At t=4k for each nonnegative integer
k, R(t)=A^k, so the difference is zero. Those
parameters have an accumulation point in ℤ₂,
and the one-variable identity theorem gives
zero for every t. Thus R(t) also gives an
automorphism of U preserving K. Since F commutes
with τ, the corrected action θ=τR(−1) satisfies

    θ⁴ = A R(−4) = 1.

Moreover R(−1)−1 sends L into 32L. Thus the
two quartic norms agree on U/(K U³²), and a
fibre above 7/8 there is full by the class-three
density gap. The unequal-depth proof applies
to θ from precisely that shallow identity.

The second congruence hypothesis ensures that
the fourth root preserves the unequal-depth
kernel. It is automatic for a common-depth
kernel, but is a separate condition for an
arbitrary Lie ideal M.

### Removing the relative congruence assumption on the kernel

Suppose τ lifts an action of order dividing four
on P=U/K, with U uniform and M=log(K) an open
Lie ideal. Assume only (τ⁴−1)L⊆128L, with no
relative congruence on M. A quartic fibre of
density above 7/8 then forces derived length
at most seven for P.

Put C=τ⁴−1. On the image of U⁴ in P the finite
Lie presentation above identifies the underlying
additive module with 4L/(M∩4L). Since τ⁴ induces
the identity on P, this gives 4CL⊆M. Together
with CL⊆128L, it implies

    C^j L ⊆ 128^(j−1)(M/4)    for j≥1,

where the fractional lattice sits in ℚ₂⊗L. Thus
F=log(τ⁴)/4 sends L into M/16 as well as into
32L. The exponential series then shows
(exp(tF)−1)L⊆M/16 for all t in ℤ₂: the j-th
term maps into 32^(j−1)(M/16)/j!, contained in
M/16. The same identity-theorem argument as
before gives the order-dividing-four correction
θ=τ exp(−F) on L, agreeing with τ modulo 32L.

The correction need not preserve M. Instead set

    M₊ = M+θ(M)+θ²(M)+θ³(M).

This is a θ-invariant Lie ideal, and it lies in
M/16 because τ preserves M and θ−τ maps L into
M/16. In particular 16M₊⊆M. The projected norm
modulo K U³² still agrees for the two actions,
and the density bound makes it full there.
For the fixed lattice L₀ of θ we therefore have
4L₀⊆M+32L. Applying 1+θ+θ²+θ³ with the larger
ideal M₊ gives

    16L₀ ⊆ (M₊∩L₀)+32L₀.

As before, iteration in the finite quotient
forces 16L₀⊆M₊, so 256L₀⊆M. Using D=256E in
the external graded Lie construction now puts
the fourth derived lattice over M and covers
1024L under the sum map. This bounds the derived
length of P^1024 by four. Its quotient in P
has class at most five, hence derived length
at most three, which gives the claimed seven.

The larger ideal is used only additively and
in the fixed-lattice argument. No assertion
that its exponential is an intermediate
normal subgroup is needed.

### A direct finite BCH argument with no uniform lift

Let (A,b) be a finite ℤ₂-Lie ring, with no restriction
on its nilpotency class, and use the integral BCH
product for the bracket 4b to form P. Let θ preserve
b and have order dividing four. If the quartic
norm fibre has density greater than 7/8, then P
has derived length at most five. No uniform cover
of P or of the action is needed.

The subgroup P³² is the additive set 32A because
BCH powers are additive multiples. The quotient
by it has class at most three: each group
commutator of an element in 4^j A with an
element in A lies in 4^(j+1)A, by the integral
commutator formula with bracket 4b. Thus γ₄ is
contained in 64A. The class-three density gap
makes the norm full in P/P³². If a is fixed by
θ then its norm is 4a, so 4A^θ⊆32A. Apply the
integral operator N=1+θ+θ²+θ³, whose image is
fixed, to obtain 16A^θ⊆32A^θ. Finiteness forces
16A^θ=0.

Extend scalars to ℤ₂[i]. Take the external
graded Lie ring E of the four eigenspaces,
using the original bracket b here, and write
σ for summing the components. E is a direct
sum by construction even when the eigenspaces
inside the finite module intersect. The
Fourier identities imply σ(E)⊇4A_S as before.
For D=16E the grade-zero component has zero
image under σ, since the fixed module after
extension is A^θ in each of the two scalar
coordinates. Hence σ annihilates the graded
ideal generated by that component, and the
depth-three graded argument gives σ(D^(3))=0.

All the BCH calculations on D and its derived
Lie subrings use bracket 4b. Their coefficients
are 2-adically integral and tend to zero in
degree, so they can be evaluated directly on
these finite additive groups. Functoriality
of the polynomial terms transfers the bound
to the BCH image σ(D), which contains 64A.
Thus P⁶⁴ has derived length at most three, and
P/P⁶⁴ has class at most three, giving the
claimed five. This proof allows torsion of
different orders and does not apply Lazard's
torsion-free correspondence to the finite
section.

In particular it covers a finite BCH section
even if its bracket b is not nilpotent, where
the earlier free nilpotent lift construction
first passed to fourth powers. The remaining
presentation problem is whether the sections
of interest carry compatible b and θ at a
bounded power depth.

For the application at a bounded power depth,
let V=P^(2^s) have such a presentation and assume
that conjugation by P and by the original coset
representative preserves its bracket b. If more
than 7/8 of Pj passes the fourth-power test,
some V-coset inside Pj has density above 7/8.
Choose a good representative j₀ of that coset.
Its fourth power is one and its action on V
still preserves b, by the equivariance hypothesis.
The direct finite argument applies to Vj₀,
giving derived length at most five for V.
For powerful P, the quotient by V has class
at most ⌈s/2⌉, so this also bounds the
derived length of P in terms of s alone.
This uses a dense coset of the power subgroup
and has no dependence on its index.

### Additive action on a finite BCH section is enough

In the finite BCH setting, an automorphism f of the
group that is also additive need not be assumed to
preserve the chosen rescaled bracket b. Its restriction
to 2A necessarily preserves b, and this suffices
for an absolute derived-length bound.

Let I be the Lie ideal generated by all deviations

    f(b(X,Y)) − b(f(X),f(Y)).

For any nested bracket, the discrepancy between
applying f after the bracket and applying it to
each input belongs to I. This follows by induction
on the bracket, using additivity of f and the
ideal property. On comparing the BCH product
before and after f, the degree-one terms cancel
and the degree-two discrepancy is twice the
displayed generator of I. All higher bracket
coefficients are divisible by four. Indeed the
denominator estimate above gives valuation at
least m−1−v₂(m) for degree m, at least two for
m≥3 except m=4. In degree four the BCH term has
coefficient ±1/24 for a nested bracket of the
original bracket 4b, so its coefficient in b
has valuation three. The two BCH products agree
because f is a group automorphism. Thus twice
each generator lies in 4I, and ideal generation
gives 2I⊆4I. Iteration in the finite 2-group I
gives 2I=0. By bilinearity the bracket deviations
on 2A vanish.

Inner automorphisms of a BCH group are additive
and preserve b: their action is the integral
series exp(4 ad_b X), evaluated on A. The formal
conjugation identity and derivation identity
give these assertions after absorbing the
denominators into powers of four. Now if a
positive shifted quartic has fibre density
greater than 7/8 and its coefficient action is
additive, choose a dense coset of P²=2A and a
good representative of it. Its action is the
original additive action composed with an
inner automorphism, so remains additive, and
has order dividing four since the representative
has fourth power one. On 2A it preserves b by
the argument above. The finite BCH descent
result bounds the derived length of P² by six.
Since P/P² is elementary abelian, P has
derived length at most six.

This reduces the equivariance requirement to
additivity for the given presentation. It does
not assert that an arbitrary group automorphism
of a finite BCH group is additive.

### Additivity can fail on the whole finite BCH presentation

There is a finite BCH group with a full quartic
action of exact order four whose action is not
additive in the given coordinates. Let
A=(ℤ/4ℤ)^4 with coordinates (x,y,z,w), set
b(e₁,e₂)=e₃, and take all other basic brackets
zero. The integral BCH law for 4b is

    u*v = u+v+2b(u,v).

In this finite module 4b vanishes, but the
integral rescaled BCH coefficient of b is two
and can be nonzero. The coordinate change
ψ(x,y,z,w)=(x,y,z+2xy,w) is an involution and
sends the BCH law to ordinary addition:
its cross term cancels the 2b correction.
Conjugate the ordinary additive quarter-turn
J(x,y,z,w)=(−z,−w,x,y) by ψ. The result
f=ψ⁻¹Jψ is a group automorphism of exact
order four with full quartic norm, as J²=−1
on the additive group. However f(e₁)=e₃ and
f(e₂)=e₄, whereas f(e₁+e₂)=2e₁+e₃+e₄.
Thus it is not additive in A. The example is
an obstruction for the specified presentation,
since the abstract group also has an additive
presentation using zero bracket.

There is a canonical positive result on squares
when b has class at most two. If X=u² and Y=v²
are in the square subgroup, then additive sum
in the BCH coordinates can be written entirely
in group operations as

    X+Y = (X*Y)*[u,v]⁻²,

with [u,v]=uvu⁻¹v⁻¹. Indeed the log of this
commutator is exactly 4b(u,v), while the
BCH correction for 2u and 2v is 8b(u,v).
These central corrections cancel. The formula
is independent of the two square roots by
bilinearity, or directly from its additive value.
Hence every group automorphism preserves addition
on 2A in this class-two case. The preceding
additive-action argument then makes it preserve
the chosen b on 4A.

This identifies where the general presentation
question remains: the higher-class terms must
be controlled without assuming additivity on
the power subgroup or a bound on the Lie class.

### No bounded-depth two-generator word for BCH addition

There is no fixed power depth at which addition
in all finite BCH sections can be expressed by a
group word in two chosen roots. More strongly,
for each q=2^s there is a finite BCH section and
two elements u,v for which the additive sum of
u^q and v^q lies outside ⟨u,v⟩.

Use two noncommuting variables X,Y and consider

    F=exp(q(log(1+X)+log(1+Y))).

The coefficients of X^j Y form the one-variable
series

    G(X) = ((1+X)^q−1)/log(1+X).

Indeed a term with just one Y in the last position
has one factor qY at the end of the exponential
product, with all preceding factors coming from
q log(1+X). The resulting series is
q Σ_(k≥0) (q log(1+X))^k/(k+1)!.

Some coefficient of G is not 2-adically integral.
Otherwise it would converge throughout |X|₂<1.
Choose a primitive 2-power root of unity ζ of
order larger than q. The point X=ζ−1 lies in
that disk and log ζ=0, whereas ζ^q−1≠0. The
identity G(X)log(1+X)=(1+X)^q−1, which holds
as a power series at zero, would then give a
contradiction by evaluation at ζ−1.

Let X^jY be a monomial of length d witnessing
the nonintegral coefficient. Use the associative
augmentation ideal I of the free algebra on
X,Y truncated above degree d, with coefficients
in ℤ/2^(2d)ℤ, and its commutator Lie bracket b.
In the BCH law for 4b choose coordinates u,v
given by log(1+4X)/4 and log(1+4Y)/4. These
are integral, and the matrix-free exponential
realization sends u,v to 1+4X,1+4Y. Every word
in these generators has its degree-d
coefficients divisible by 4^d, hence zero
in the chosen reduction. But the additive
sum q(u+v) has exponential obtained by
substituting 4X,4Y in F. Its X^jY coefficient
is 4^d times the nonintegral coefficient and
is nonzero in the reduction. The exponential
realization here is used as a homomorphism
from the BCH section to 1+4I; it need not
be injective for the obstruction.

This rules out a fixed-depth formula using
only products, inverses and powers of two
chosen roots, such as the class-two square
formula. It leaves open a canonical
additive structure using auxiliary elements
or intrinsic subgroup data.

### Positive-density shifted quartics in a fixed virtually uniform group

Let P be a compact pro-2 group with an open uniform
subgroup V that is normal in P and invariant under
a given normalizing coefficient j. The coefficient
may act with order greater than four; assume
j⁴∈P so that the fourth powers of Pj lie in P.
On each of the finitely many V-cosets in Pj, the
fourth-power fibre is either full or has Haar
measure zero. If any coset is full, V has derived
length at most four.

To see this, take a coset Vr. If r⁴∉V, the coset
has no solutions, since r normalizes V. Otherwise
the expression (vr)⁴ in V is the product of four
conjugation twists of v followed by the constant
r⁴. In uniform logarithmic coordinates the twists
are linear and multiplication is given by the
restricted BCH series. Thus the logarithm of the
expression is a vector of restricted analytic
functions on the full lattice. If a coordinate
is nonzero as a function, its zero set has measure
zero by the multivariable Strassmann argument
above. Otherwise the entire coset is good.

In a full coset select a representative r₀ with
r₀⁴=1. Its conjugation action on V then has order
dividing four and satisfies the full splitting
identity there. The fixed-free Lie argument
gives the derived-length bound for V. This does
not require a finite-order lift of the action
defined by the original coefficient j.

For the finite quotients by V^(2^n), the densities
of the shifted fourth-power fibres decrease to
F/[P:V], where F counts the full V-cosets in Pj.
This is continuity of Haar measure along the
nested congruence tests; partial cosets contribute
zero in the limit. In particular positive
density bounded away from zero at arbitrarily
deep levels of one fixed virtually uniform
group yields a common soluble subgroup V of
derived length at most three in all the finite
images. The index depends on the chosen group;
the result makes no uniformity claim when the
ambient group varies.

### Equivariant finite BCH presentations for associative congruence sections

Let R be a finite associative ring whose additive
group is a 2-group, inside a unital ambient ring,
and set P=1+4R. Suppose the coefficient normalizes
the additive subring 4R by conjugation. Then a
shifted quartic fibre of density greater than 7/8
in Pj forces derived length at most six for P.
The coefficient need not normalize R itself.

The fourth powers fill 1+16R. Indeed the formula
for (1+4a)⁴ is 1+16(a+6a²+16a³+16a⁴), and the
parenthesized map is onto R: it is the identity
modulo 2R, and changing a by 2^k b changes the
value by 2^k b modulo 2^(k+1)R. Induction over
the finite power filtration proves surjectivity.

On A=16R define the rescaled Lie bracket by

    b(4u,4v)=4(uv−vu),      u,v in 4R.

The definition is independent of the lifts,
since ambiguity is killed by four. It satisfies
Jacobi by computing the nested brackets on the
chosen lifts in 4R, and the original commutator
bracket of the associative ring on A equals 4b.
Both the coefficient action and conjugation by
elements of P preserve 4R as a ring, so both
preserve this bracket on A.

The exponential and logarithm on this section are
the finite-ring series evaluated using a lift u:

    exp(4u) = 1+Σ_(k≥1) (4^k/k!)u^k,
    log(1+4u) = Σ_(k≥1) (−1)^(k+1)(4^k/k)u^k.

Their coefficients are integral multiples of four,
tend to zero 2-adically, and are insensitive to
changing u by an element killed by four. The
formal inverse and product identities apply after
absorbing these denominators in the factors of
four. Thus they identify 1+16R with the finite
BCH group for 4b in the additive coordinates A.
The same formulas commute with conjugations
preserving 4R, even without an action on R.

Choose a dense coset of P⁴ inside Pj and a good
representative of it. Its action preserves b and
has order dividing four, so the direct finite
BCH theorem gives derived length at most five
for P⁴. The commutators of P lie in 1+16R, so
P/P⁴ is abelian and the bound for P is six.
The input here is an actual associative
congruence group, not an arbitrary subgroup
of one.

### Intrinsic addition on deep powers at bounded Lie class

A fixed bound on Lie nilpotency class gives an explicit
depth at which auxiliary structure is unnecessary. Let
a finite additive 2-group carry a Lie bracket for which
the BCH group is defined, with Lie class at most c.
Assume its BCH coefficients are interpreted integrally
as in the powerful model above. There is a group word
in two variables whose value on exp(X), exp(Y) is
exp(D_c(X+Y)), where

    D_c = ∏_(k=2)^c (2^k − 2).

Start with W₂(x,y)=xy. If the formal logarithm of Wₖ
is d(X+Y) plus terms of degrees at least k, define

    W_(k+1)(x,y) = Wₖ(x,y)^(2^k) Wₖ(x²,y²)^(-1).

The homogeneous terms of degree k cancel because
substituting 2X and 2Y multiplies that term by 2^k.
The linear terms are multiples of X+Y, so their mutual
bracket vanishes. Every remaining bracket in this BCH
product has degree at least k+1. The linear coefficient
becomes (2^k−2)d. Iterating through k=c proves the word
identity formally and hence in the integral finite BCH
model. Each factor has 2-adic valuation one, so
D_c=2^(c−1)u with u odd.

Let N be the set of 2^(c−1)-th powers. For a,b in N,
choose roots x,y of that degree, evaluate W_(c+1)(x,y),
and apply the inverse of the odd power u on the cyclic
subgroup generated by the result. The answer has
logarithm log(a)+log(b). Thus the output is independent
of both roots. N and this addition are preserved by
every group automorphism, including a coefficient action.
For c=1 take the word xy and depth zero.

The depth here grows with the class bound. The earlier
two-root obstruction concerns a single fixed depth
across unbounded classes, so this construction leaves
that case open.

### The rescaled bracket on the same deep powers

For the BCH group of a finite Lie ring (A,b) with
BCH bracket 4b and class at most c, the subgroup
N of 2^(c−1)-th powers also recovers the *rescaled*
bracket b on 2^(c−1)A from the ambient group alone.

For c≥2 start with V₃(x,y)=xyx⁻¹y⁻¹, whose logarithm
starts with [X,Y]=4b(X,Y). Use the recurrence

    V_(k+1)(x,y) = Vₖ(x,y)^(2^k) Vₖ(x²,y²)^(-1)

for 3≤k≤c. When log Vₖ has degree-two term d[X,Y]
and other terms of degrees at least k, the degree-k
terms cancel. The two degree-two terms are proportional,
so the BCH cross terms begin in degree at least k+2.
The new degree-two coefficient is (2^k−4)d. Thus
log V_(c+1) is exactly E_c[X,Y], with

    E_c = ∏_(k=3)^c (2^k−4) = 2^(2c−4)v,   v odd.

If a,b₀ in N have logarithms 2^(c−1)X and 2^(c−1)Y,
evaluate that word on corresponding roots and invert the
odd power v in the cyclic subgroup generated by its
value. Its logarithm is

    2^(2c−2)b(X,Y) = b(log a, log b₀).

In particular the output is in N, and root ambiguity
cancels without any division by an even integer inside
the finite additive group. For c=1 the bracket is zero.
Together with the addition word this makes the whole
rescaled Lie structure on N equivariant under every
ambient group automorphism, including a coefficient of
order dividing four. A near-full quartic fibre restricts
to a near-full fibre on at least one N-coset. Translating
by a good representative of that coset gives an action
preserving this intrinsic Lie structure, so the direct
finite BCH bound applies there. The loss of depth still
depends on c.

### Intrinsic Lie operations modulo a growing power depth

There is a class-independent congruence version of the
class-two words. Let P be the finite integral BCH group
for 4b on A, with b arbitrary. For r≥0 work modulo the
characteristic subgroup P^(2^(3r+2)), whose additive set
is 2^(3r+2)A. On 2^r A the resulting multiplication is

    X*Y = X+Y+2b(X,Y)  mod 2^(3r+2)A.

Indeed a homogeneous term of degree m≥3 contains a
factor 2^(mr) by multilinearity. Its coefficient in the
rescaled BCH law is divisible by four by the coefficient
estimate above, including the explicit degree-four term.
The remaining correction 2b is central on 2^r A in this
quotient, since bracketing it again in the correction
gives a factor 2^(3r+2).

Choose x,y in P^(2^r) with squares a,b₀ in P^(2^(r+1)).
The following intrinsic expressions recover both Lie
operations on the squares modulo the same characteristic
subgroup:

    log(a b₀ [x,y]^(-2)) = log(a)+log(b₀),
    log([x,y]) = b(log(a),log(b₀)).

For the first identity the correction in multiplying the
squares is 8b(log x,log y), canceled by the inverse square
of the commutator. For the second, the log of the
commutator is 4b(log x,log y) by the central correction
law. In both formulas the result depends only on the
squares in the quotient. Consequently every automorphism
of P preserves addition and the *rescaled* bracket on

    2^(r+1)A / 2^(3r+2)A,

with no nilpotency bound on b. This Lie section has
additive exponent dividing 2^(2r+1). A dense quartic fibre
passes to a dense fibre on a coset of the corresponding
characteristic group section. After translating by a
good representative, the direct finite BCH argument
bounds the derived length of the section by six.

The resulting estimates concern sections with finite
upper and lower endpoints in the power filtration. A
bound for all these sections alone does not give a
uniform bound for the full power subgroup: the upper
endpoint grows only when the lower endpoint grows too.

### A doubly logarithmic derived-length bound in the BCH family

The bounded-class words and the power-section argument
combine to give a stronger quantitative estimate. Let
P have integral BCH coordinates (A,4b) as above, and
write P_m for its characteristic subgroup of 2^m-th
powers. If a shifted quartic fibre in Pj has density
greater than 7/8, then for any integers r≥1 and c≥2,

    dl(P_(r+c−1) / P_((c+1)r)) ≤ 6

whenever the upper endpoint exceeds the lower endpoint.

Indeed on 2^r A modulo 2^((c+1)r)A the rescaled Lie
bracket b has class at most c. Every iterated bracket
on c+1 entries carries a factor 2^((c+1)r), and every
term of the integral BCH law of that degree or higher
vanishes for the same reason. Apply the bounded-class
words to this section. They recover its Lie operations
on the subgroup of 2^(c−1)-th powers, namely the section
in the display. For the fibre argument first pass to
P/P_((c+1)r), where density cannot decrease. Average over
the cosets of the displayed characteristic subgroup,
then translate a dense coset by a good representative.
That representative acts on the subgroup by an
automorphism of the larger section P_r/P_((c+1)r); it
therefore preserves the recovered operations. Apply
the direct finite BCH bound to this action.

Taking c=r+1, the section runs from depth 2r to depth
r(r+2). Start at r₀=4 and set r_(i+1)=⌊r_i(r_i+2)/2⌋.
Then P_(2r_i)/P_(2r_(i+1)) has derived length at most
six, being a quotient of the displayed section.
The inequality r_(i+1)≥r_i²/2 implies
r_i≥2·2^(2^i). If the additive exponent is 2^e,
P_e=1, and it takes O(log log e) sections to reach
depth e. The initial quotient P/P₈ has class at most
four, since each commutator adds at least two to the
depth. Summing derived lengths along this characteristic
series gives dl(P) ≤ 3+6k whenever 2r_k≥e. This uses no
equivariance assumption on the original BCH coordinates
and works even with mixed additive exponents. A bound
independent of e would still be needed for the
unrestricted problem.

### A uniform bound from additive orders of bounded spread

The section proof gives an absolute bound when A is
homocyclic, even though an automorphism of P need not
preserve the chosen Lie operations on A. It also gives
a bound for any fixed spread of the cyclic summand
orders. Write the additive group as a direct sum of
cyclic groups of orders 2^(e_i), with e=max e_i and
e−h=min e_i. Omit trivial summands.

Take r=⌈√e⌉ and c=r+1, so (c+1)r≥e. The power
section argument now recovers addition and b on the
actual subgroup with additive set B=2^(2r)A. A good
representative of a dense coset preserves these
operations. Use the Lie-ring conclusion of the
direct finite BCH proof, before taking its group
quotient: the image σ(D) contains 64B and has third
Lie derived subring zero. Hence

    0 = (64B)^(3) = 2^(16r+48) A^(3),

where the superscripts on Lie subrings denote derived
steps for b. The equality uses bilinearity at every
bracket, with eight inputs in a third derived word.

Put M=16r+48. If e−h≥M, the kernel of multiplication
by 2^M on each cyclic summand lies in 2^(e−h−M)A.
Consequently

    A^(4) ⊆ 2^(2(e−h−M))A.

If e≥2(h+M), the right side is zero. The integral BCH
product descends through Lie ideals and is abelian on
a Lie-abelian quotient. Induction therefore gives
group derived length at most four in this case.

In the homocyclic case h=0, e≥1280 suffices for the
inequality, using r≤√e+1. A uniform bound of eight
holds at every exponent. For e≤510 the elementary
commutator estimate [P_a,P_b]≤P_(a+b+2) puts the eighth
group derived subgroup in P_510=1. For e>510, the third
derived subgroup is in P_(e−M). Three applications of
the same estimate put the sixth derived subgroup in
P_(8(e−M)+14). This is trivial because 7e≥8M−14:
using M≤16√e+64, the lower bound 7e−128√e−498
is positive at e=510 and increasing thereafter.
For fixed h the same argument gives a finite bound by
using the elementary estimate on the finitely many e
below the inequality threshold. With arbitrary spread
the low-order direct summands can lie in the kernel
without being deep powers, so the division step does
not extend directly to that case.

### Characteristic torsion layers with homocyclic factors

The bounded-spread result also gives a uniform bound when
the number of distinct cyclic summand orders is bounded,
even if the gaps between those orders are arbitrarily
large. Write the distinct exponents as 0=e₀<e₁<⋯<e_t.
The additive torsion subgroup A[2^u] is a Lie ideal:
2^u b(X,Y)=b(2^u X,Y). Its BCH group is characteristic
in P, since the additive multiples 2^u X are the
corresponding group powers. Write this subgroup as K_u.

The factors K_(e_i)/K_(e_(i−1)) are homocyclic of additive
exponent 2^(e_i−e_(i−1)). On a cyclic summand of A with
exponent below e_i, the two torsion subgroups coincide.
On every summand with exponent at least e_i, their
orders are 2^e_i and 2^e_(i−1), respectively, giving the
claimed factor. The factors retain the induced integral
BCH product. To transfer density, first select a dense
K_(e_i)-coset in Pj and translate by a good representative.
Projection to the factor then preserves or increases
the passing density, since every passing element projects
to a passing element and all projection fibres are equal.
The homocyclic result gives dl(P)≤8t by extension. On
an individual factor the contribution can be improved
to four for a gap of at least 1280, or to the elementary
commutator-depth bound for a small gap.

There is also a torsion-based recurrence without a bound
on t. With e the exponent depth, put M=16⌈√e⌉+48.
The deep-section Lie derived-word estimate gives
A^(3)⊆A[2^M] whether or not the cyclic orders have bounded
spread. It follows that P^(3) in the *derived-series*
notation is contained in K_M, by passing to the BCH
quotient by that Lie ideal. A dense K_M-coset gives
the same hypothesis on K_M, with exponent depth at
most M. Thus the worst-case derived length F(e) in
the finite integral BCH family satisfies
F(e)≤3+F(M) when M<e. This recovers the doubly logarithmic
order of growth through the torsion filtration, with three
derived steps per iteration. A uniform bound for
unrestricted exponents would need a stronger restriction
on what remains in K_M after these three steps.

### A uniform bound for all finite integral BCH presentations

The fourth Lie derived-word estimate on *all* power
quotients gives a uniform result even with arbitrary
additive orders. Let P have integral BCH coordinates
(A,4b), and suppose a shifted quartic fibre has density
greater than 7/8. No compatibility between the original
coefficient action and b is assumed. Then dl(P)≤18.

For every m≥1, the quotient by P_m has BCH coordinates
(A/2^m A,4b). Its shifted quartic passing density is
at least that upstairs. The deep-section result on
this quotient gives, for M(m)=32⌈√m⌉+96,

    2^M(m) A^(4) ⊆ 2^m A.

Here A^(4) denotes the fourth Lie derived subring.
This estimate can be used separately at the order of
each cyclic summand. Choose an additive cyclic
decomposition A=⊕ C_i with |C_i|=2^e_i, and let x_i
be the C_i component of x∈A^(4). Taking m=e_i in
the display makes the C_i component on its right zero.
Thus 2^M(e_i)x_i=0 and x_i is divisible in A by
2^max(0,e_i−M(e_i)). The cyclic projections need
no equivariance or compatibility with b.

For x,y∈A^(4) consider a bracket of their components
x_i,y_j, and order the indices so e_i≥e_j, using
antisymmetry if needed. If e_i≥8192 then
e_i−M(e_i)≥M(e_i)≥M(e_j), using monotonicity and
the inequality e≥2(32√e+128) for e≥8192.
Write x_i=2^M(e_j)u. Since 2^M(e_j)y_j=0, bilinearity
gives b(x_i,y_j)=0. Hence only pairs of components
from summands of exponent depth below 8192 contribute
to b(x,y). Their brackets are killed by 2^8192.
By summing over the pairs and then over all generating
brackets, A^(5) is killed by 2^8192.

The group fifth derived subgroup lies in the BCH
subgroup on A^(5), since BCH is abelian on each
successive Lie derived quotient. This BCH subgroup
itself has derived length at most thirteen: each
commutator on powers of depths a and b has depth
at least a+b+2 for the integral product using 4b,
and 2(2^13−1)≥8192. Adding the first five group
derived steps proves the bound. The mixed-exponent examples above already exclude a
universal presentation at bounded power depth, even
under full quartic density. They are metabelian, so
passing to a bounded derived step or using an intrinsic
commutator estimate remains possible.

### A fourth-power presentation for every class-two 2-group

The depth-two presentation holds in all finite 2-groups
of class at most two, with no powerfulness assumption.
Let F be the free class-two pro-2 group on a finite
generating list for P, and let K be the kernel of the
surjection F→P. Use class-two rational logarithmic
coordinates with generator logs X_i and central basis
Z_ij=[X_i,X_j] for i<j. In the ambient rational BCH
group, F is the compact set of ordered generator powers
followed by central powers, with all exponents in ℤ₂.
The class-two product collects this set into itself,
and the ordered form also gives the map onto P.

For an ordered element of F with generator exponents
a_i and central exponents z_ij, its logarithm is

    Σ a_i X_i + Σ (z_ij + a_i a_j/2) Z_ij.

Therefore the fourth-power subgroup of F is exp(L),
where L is spanned over ℤ₂ by 4X_i and 2Z_ij. In one
direction the log of every fourth power lies in L and
L is BCH-closed. In the other direction F⁴ contains
exp(4X_i), exp(4Z_ij), and exp(2Z_ij): compare the
fourth power of exp(X_i)exp(X_j) to the ordered product
exp(4X_i)exp(4X_j). Their central coordinates differ
by 6Z_ij, and 4 and 6 generate 2ℤ₂. Ordered products
of these elements give all of exp(L).

Equip L with b=[ , ]/4, which is an integral central
bracket on this lattice. If U∈log(K∩F⁴) and V∈L,
the group commutator of exp(U) with an element of F
whose generator exponents are those of V divided by
four has logarithm b(U,V). Normality of K and
b(U,V)∈L show b(U,V)∈log(K∩F⁴). Consequently
M=log(K∩F⁴) is also additive: the BCH product of
two elements of M has the correction 2b(U,V), which
is central and can be subtracted by multiplying by
its inverse in K∩F⁴. Inverses and powers give the
remaining additive subgroup properties, and closure
gives the ℤ₂-module property. Thus M is a b-ideal,
and L/M gives the integral BCH presentation of P⁴.

The descending-kernel argument uses division of the
noncentral generator coordinates of V by four; this
need not divide its central coordinates. This works
because the latter disappear in a class-two bracket.
The same shortcut gives no control over intermediate
commutator coordinates in higher class.

### Sharper exponent control on the fifth Lie derived subring

The same component calculation improves the general
finite BCH bound from eighteen to fifteen. With
e_i≥e_j, the order depth of b(x_i,y_j) is bounded by

    max(0, min(e_i,M(e_i)) − max(0,e_i−M(e_i))).

Indeed the depth of y_j is at most min(e_j,M(e_j)),
which is at most min(e_i,M(e_i)). The component x_i
is divisible by 2^max(0,e_i−M(e_i)), and moving that
power across the bracket subtracts the depth shown.

If e_i≤2046, the display is at most 2046. If e_i>2046,
then e_i>M(e_i) and the displayed depth is bounded by
max(0,64√e_i+256−e_i), since M(e_i)≤32√e_i+128.
The latter function before taking the maximum decreases
for e_i≥2046 and is less than 2046 there. Thus A^(5)
has exponent dividing 2^2046. The elementary commutator
estimate gives derived length at most ten for its BCH
group, since 2(2^10−1)=2046, and the total bound is fifteen.

### The mixed-order obstruction can survive a derived step

For every s≥0 there is a finite powerful 2-group G
whose derived subgroup, after taking 2^s-th powers,
still violates the commutator-order condition for an
integral BCH presentation. This example does not
impose a shifted quartic density condition.

Set m=2^(s+2), choose b>s, and let A have generators
e_j of additive order 2^(b+2j) for 0≤j≤m+1. Use
e_j=z^j as notation for the additive coordinates.
Let F send e_j to 4e_(j+1) and the last generator to
zero. Put S=1+F, and take t of the same order as S.
On A define U by the substitution

    z ↦ ((1+4z)^5−1)/4,

truncating above degree m+1. In U(e_j), the coefficient
at e_k for k>j is divisible by 4^(k−j), so the map
respects the orders of the generators. Its diagonal
coefficients are 5^j and U−1 maps A into 4A.
In particular U is invertible and its order is a
power of two, by the filtration of endomorphisms
mapping A into successive powers of 2. Substitution
gives USU⁻¹=S^5.

Let a cyclic group of 2-power order act on A⋊⟨t⟩
by U on A and t↦t^5, choosing its order to be that
of the resulting automorphism. The two component
actions have 2-power order, so this is possible.
Write G for this iterated semidirect product.
Commutators among the three generating factors lie
in 4A or ⟨t⁴⟩, both in G⁴. Hence G is powerful.
Its derived subgroup contains 4e₁=(S−1)e₀ and t⁴.

Now take x=2^s·4e₁ and y=t^m in (G′)^(2^s).
The displacement (S^m−1)x has e_(m+1) coordinate
2^(s+2+2m), from the top binomial term alone.
That coordinate has order 2^(b−s), the order of x.
The displacement is killed by the order of x
because S is additive. Thus a commutator of these
two elements preserves the full order of x.
This contradicts the two-power drop required by
an integral BCH presentation. In this example G′
lies in the metabelian subgroup A⋊⟨t⟩, so the
construction deals with one derived step only.

### Why the derived-step example lacks a dense quartic with invariant base

For an action on the iterated semidirect product above
that preserves the additive base A, there is a direct
density obstruction. Pass to H=G/A, the metacyclic
quotient generated by t and the image of the outer
generator. If |t|=2^h with h≥4, then H′=⟨t⁴⟩.
Conjugation on H′ induces a cyclic quotient C of H
of order 2^(h−4): the order of multiplication by 5
on a cyclic group of order 2^(h−2) is 2^(h−4).
The computation also gives the trivial quotient at
h=4.

Every automorphism of H preserves H′ and acts
trivially on the induced conjugation quotient C.
Indeed Aut(H′) is abelian, so conjugating the
action operators by the restriction of any
automorphism leaves the operators unchanged.
Thus if a coefficient normalizes G, preserves A,
and has fourth power in G, the projected shifted
quartic equation on C is 4x+d=0 for a constant d.
The passing density upstairs is at most
min(1,4/|C|), which is at most one half for h≥7.
Here h can be made large: (1+F)^m applied to e₀
already has a top component of order 2^b, and
the action of 1+F on the first two coordinates
alone has order at least 2^b. Consequently the
examples with large b do not give a near-full
quartic fibre under a coefficient preserving A.
The argument leaves open coefficients moving A
and constructions with noncyclic derived actions.

### Determinant obstruction for noncyclic actions

The cyclic-derived-quotient test extends to any characteristic
homocyclic section. Suppose the coefficient normalizes G, has
fourth power in G, and preserves a section M=N/K of G, where N
and K are normal in G and M is isomorphic to `(ℤ/2^e)^r`.
For example, one can take a homocyclic derived subgroup of a
coefficient-invariant quotient. Let ρ be the representation of G
on M by conjugation and let T be the action of the coefficient on
M. The shifted quartic equation `(xg)^4=1` then implies

    det(T)^4 det(ρ(g))^4 = 1  in (ℤ/2^e)×.

Put D = det(ρ(G)). Every determinant value in D has equally
many preimages in G. The displayed equation on D has either
zero solutions or exactly |D[4]| solutions, where D[4] is the
kernel of the fourth-power map. The original fibre therefore
has density at most 1/|D^4|. In particular any determinant of
order greater than four gives a bound of one half, even when
the conjugation action itself is nonabelian. This calculation
also works with any abelian quotient of Aut(M) in place of
the determinant, provided the section is preserved.

For a concrete noncyclic action, take a direct product of two
copies of the derived-step example and first pass to the
quotient by the product of their additive bases. If both copies
have the same |t|=2^h, the resulting derived group is homocyclic
of rank two and exponent 2^(h−2). The two outer generators act
as diag(5,1) and diag(1,5), so their actions generate a
noncyclic group for h≥5. Their determinant image is the full
cyclic subgroup generated by 5 modulo 2^(h−2). For h≥7 the
density bound is 2^(6−h). It applies even to coefficients that
mix the two factors, provided they preserve the product of
the additive bases. Meanwhile each factor retains its original
mixed-order commutator in the powered derived subgroup. Thus a
noncyclic action can preserve the obstruction, but a full
quartic action in this setting requires the determinant image
to have exponent at most four on every such section.

### A full shifted quartic with paired inverse actions

A full shifted quartic can coexist with the mixed-order obstruction
on arbitrarily deep powers of a finite powerful group. Use the
additive group B from the truncated shift construction above, with
generators e_j of order 2^(b+2j) for 0≤j≤m, F(e_j)=4e_(j+1)
for j<m, and F(e_m)=0. Put S=1+F. Take A=B⊕B and
G=A⋊⟨t⟩, where t has the order of S and acts by
D=diag(S,S⁻¹). The displacement D−1 maps A into 4A, so
G′⊆4A⊆G⁴ and G is powerful.

On A let T(v,w)=(-w,v). Then T²=−I and TDT⁻¹=D⁻¹.
Consequently the assignments T on A and t↦t⁻¹ define an
automorphism α of G with α⁴=1. Extend G by a cyclic group of
order four generated by x acting by α. In the quotient by A,
every element of xG has square x², since x inverts t. Thus
(xg)²∈Ax² for every g∈G. The element x² inverts A, so
every element of Ax² squares to 1. This gives (xg)^4=1
throughout G.

For a prescribed power depth s≥0, choose m=2^s and b>s.
The elements y=t^m and v=(2^s e₀,0) belong to G^(2^s).
The displacement (D^m−1)v has first-coordinate e_m term
2^(s+2m), from the highest binomial term alone. This
coordinate has order 2^(b−s), the full order of v.
The displacement is killed by that same order because D
is additive. Hence the commutator with y preserves the
full order of v even at depth s. This rules out an integral
BCH presentation of G^(2^s) by the earlier commutator-order
test. The example is metabelian, so the obstruction still
needs to be tested inside a powered derived subgroup
under the full quartic hypothesis.

### A restriction on extending the signed-swap construction

Consider an extension with an invariant abelian normal subgroup A
and quotient H=G/A. Let α be the automorphism induced by the
quartic coefficient, and let ρ:H→Aut(A) be the conjugation
representation. It is well-defined because A is abelian. Write T
for α on A and β for α on H. Equivariance gives

    ρ(β²(h)) = T² ρ(h) T⁻².

Suppose the quotient H uses the previous signed-swap construction.
Then H′ lies in its additive base and β² acts by inversion on H′.
If T² commutes with ρ(H′), as it does when T² is scalar on A, the
display gives ρ(h) = ρ(h)⁻¹ for every h∈H′. Thus the image of
(G′)² in H′ acts trivially on A. The subgroup (G′)² has abelian
image in H′, so all of its commutators lie in A and are central
in (G′)². Hence (G′)² has class at most two. The class-two
construction above gives an integral BCH presentation on
((G′)²)⁴. For every s≥3, this subgroup contains (G′)^(2^s),
since the fourth root of each generating 2^s-th power is itself
a square in G′. The ambient integral BCH commutator-order bound
therefore holds on (G′)^(2^s). A construction retaining the
original obstruction must use a noncommuting T² action on
ρ(H′), or change the quotient construction.

### Permuting summands cannot supply the needed nonscalar square

Keep the extension and quotient hypotheses from the preceding
section. Suppose A is a direct sum of nonzero subgroups that
are individually invariant under ρ(H′) and permuted by T.
The full shifted quartic on A requires the operator identity

    I + T + T² + T³ = 0.

Indeed, (xa)^4 is the sum of the four conjugates of a in A,
and x⁴=1 follows from the case a=0. As T⁴=I, its orbits on
the summands have lengths one, two or four.

- A four-cycle is impossible. The projection of the displayed
  operator onto the starting summand, restricted to that
  summand, is the identity.
- On a two-cycle the same projection is I+T², so T² is
  inversion on both summands. Since ρ(H′) preserves each
  summand and β² inverts H′, the equivariance identity
  implies ρ(h)²=I there for every h∈H′.
- On a fixed summand the projection gives only the original
  norm identity. Reducing modulo 2 gives (T−I)³=0 on the
  quotient by twice that summand, since
  1+X+X²+X³=(X−1)³ over the two-element field.

Thus the image of the squared derived subgroup acts trivially
on the sum of all moved summands. If there are no fixed
summands, the argument from the preceding section applies to
the entire extension even when T permutes many pairs.
A candidate with this decomposition must realize the needed
noncommuting action inside a fixed summand.

### A nonscalar square from a triangular module

There is a full-quartic model in which the square acts
nonscalarly on one invariant module. Take finite abelian
2-groups C and B, put V=B⊕B, and let S be an automorphism
of B of 2-power order. On A=C⊕V let t act by
diag(I,S,S⁻¹). Let a t-invariant subgroup U of Hom(V,C)
act by the shears (c,v)↦(c+u(v),v), and form
G=A⋊(U⋊⟨t⟩). On A use T=diag(−I,J), where
J(v,w)=(−w,v). Take U also invariant under conjugation by T.
The automorphism α of G acts by T on A, by that conjugation
on U, and by inversion on t. These assignments respect
the relations since T conjugates the operator for t to its
inverse.

Every element of the coefficient coset in the quotient by A
has fourth power one. Indeed its square has trivial t-component
and acts on U by the square of conjugation by T, which inverts
every shear. The action R on A of any element of the coefficient
coset is triangular. Its action on C is −I, and its action on
A/C has square −I because J inverts diag(S,S⁻¹) by conjugation.
Therefore R²+I maps into C, and (R+I)(R²+I)=0. In the split
extension this is exactly the additional norm identity needed
for the whole coset to have fourth power one.

Here shear operators on A can fail to commute with T²:
T² is I on C and −I on V, so it inverts the shears.
However, any commutator of an element of A with a 2^s-th power
of a shear is given by 2^s u(v). Its order is at most the order
of v divided by 2^s, with minimum order one. This triangular
model realizes the nonscalar action, but the shear-power
calculation still leaves a commutator-order drop at large
depth. It does not supply the desired deep derived obstruction.

### The triangular family has examples of derived length three

Write H=U⋊⟨t⟩ in the triangular construction. The derived
subgroup is [A,H]⋊[U,t]. It lies in A⋊U, whose commutators
lie in the central subgroup C, so G′ has class at most two.
The class-two fourth-power lemma applies directly to G′.
It gives an integral BCH presentation on (G′)⁴, and the
commutator-order bound applies on every (G′)^(2^s) for s≥2
by inclusion. This covers products of powered elements as
well as the individual shear powers tested above.

The derived subgroup need not be abelian. For n≥7 take
B=C=ℤ/2^n, S=5 and U=4 Hom(V,C), with t of the order of S.
Then [A,H]=4C⊕4V. The shear commutators generate 4C,
and the two diagonal displacements generate 4V because
5−1 and 5⁻¹−1 each have valuation two. For the same reason
[U,t]=4U=16 Hom(V,C). Both commutator subgroups lie in
G⁴, so G is powerful. The second derived subgroup is
exactly 64C, obtained by evaluating 16 Hom(V,C) on 4V.
It is nonzero for every n≥7 and central, so G has derived
length exactly three. The full shifted quartic holds by the
triangular norm calculation without an upper bound on n.

### Derived length at most twelve for finite integral BCH groups

The depth-three grading bound improves the uniform estimate even
when the coefficient does not preserve the given coordinates.
Apply the bounded-class recovery on every quotient with additive
coordinates A/2^m A, using r=⌈√m⌉ and c=r+1. A good representative
of a dense coset preserves the recovered operations on the subgroup
with additive coordinates 2^(2r)(A/2^m A). The direct finite BCH
argument puts its 64-fold additive multiples in the image of a Lie
ring with zero third derived subring. The balanced third derived
word is multilinear in its eight inputs by bilinearity at every
bracket. Scaling those inputs gives

    2^M(m) A^(3) ⊆ 2^m A,    M(m)=16⌈√m⌉+48.

Apply this with m=e_i for every cyclic summand of A of order 2^e_i.
Each component x_i of x∈A^(3) has order depth at most
min(e_i,M(e_i)) and is divisible by 2^max(0,e_i−M(e_i)).
For e_i≥e_j, move the latter power across b(x_i,y_j).
Monotonicity then bounds the order depth of this bracket by

    max(0,min(e_i,M(e_i))−max(0,e_i−M(e_i))).

For e_i≤510 this is at most 510. For e_i>510 one has
M(e_i)≤16√e_i+64<e_i, and the display is at most
max(0,32√e_i+128−e_i), which is decreasing there until it
reaches zero and is already below 510 at e_i=510.
Thus A^(4) is killed by 2^510. Its BCH subgroup has
derived length at most eight, because the depth of the
d-th derived subgroup is at least 2(2^d−1), equal to
510 at d=8. The fourth group derived subgroup lies
in this BCH subgroup. Hence dl(P)≤12 for arbitrary
mixed additive orders under the near-full quartic hypothesis.

### The equivariant argument reaches sixteenth powers

For the bracket-preserving finite BCH case with density above
7/8, the earlier argument shows that 16A^θ=0. One can use
this to reach 16A, in place of 64A, without requiring the
entire grade-zero part of the external lattice to vanish
under the sum map.

After scalar extension to ℤ₂[i], let E be the external
graded Lie ring as above and now put D=4E. For each grade
separately, divide by the kernel of the sum map σ on that
grade. The direct sum of those kernels is a graded ideal
by equivariance and bilinearity. Denote the resulting
graded ring by F, so the sum map still gives a Lie
homomorphism from F to the extended finite Lie ring.

Every bracket between elements of opposite grades in F
is zero. Its image under σ is a multiple of 16 of a
bracket of original opposite-grade elements. That original
bracket is fixed by θ, hence killed by 16, and σ is
injective on each individual grade of F. The same applies
to a bracket of two grade-zero elements. Moreover F₀ is
central: its brackets have image 16 times a bracket with
an original fixed vector, and that multiple is zero by
bilinearity and 16A^θ=0. Thus F/F₀ has a quartic grading
with zero grade zero and has zero third derived subring.
Since F′ has zero component in grade zero, F^(3)=0 in F
itself.

The Fourier projectors give σ(E)⊇4A after scalar extension,
so σ(D)⊇16A and the BCH group on 16A has derived length at
most three. Descent to the original scalars follows from
their injection into the scalar extension. The quotient by
16A has class at most two, by the commutator-depth estimate.
The total bound remains five, but the power subgroup on which
the depth-three conclusion holds now starts at 16A. In the
mixed-order argument this gives the refined annihilator
M(m)=16⌈√m⌉+32, using the same eight-input scaling.

### Retaining the commutator powers gives a uniform bound of eight

Write P^[d] for the group derived series and A^(d) for the
Lie derived series with bracket b. The integral BCH law for
4b gives the simultaneous inclusion

    log(P^[d]) ⊆ 2^(2(2^d−1)) A^(d).

To see this, let L be any Lie subring of A and take
X,Y∈2^a L. Modulo 2^(2a+2)L′, the multiplication on
2^a L is X+Y+2b(X,Y). Indeed every higher BCH term
has an integral coefficient divisible by four in the
rescaled bracket and all bracket monomials of degree at
least two belong to L′. The correction is central in the
quotient, and symmetric there because interchanging X,Y
changes the sign while 4b(X,Y) vanishes. The quotient is
therefore abelian. The modulus is a Lie ideal of 2^a L
and hence defines a normal BCH subgroup. It follows that
the commutator subgroup of the BCH group on 2^a L lies
in the BCH group on 2^(2a+2)L′. Start with a=0, L=A and
iterate the recurrence a↦2a+2 to obtain the inclusion.

The earlier mixed-order calculation shows that A^(4) is
killed by 2^510 under shifted quartic density above 7/8.
Since A^(8)⊆A^(4), the displayed inclusion at d=8 makes
P^[8] trivial: the factor supplied by the commutator
powers is exactly 2^510. Thus every finite integral BCH
group under the near-full quartic hypothesis has derived
length at most eight, for arbitrary additive orders
and without any equivariance assumption on the initial
coordinates. This uses the powers contributed by the
first four group derived steps as well as by later ones.

### A seven-step criterion from the cyclic summand orders

In the deep-section recovery on A/2^m A, choose r and c to
minimize r+c−1 subject to (c+1)r≥m, instead of setting c=r+1.
For m≥7 take r and c+1 to be the two nearest integers to
half of q=⌈2√m⌉, with c+1 the larger. Their product is
⌊q²/4⌋≥m, and r+c−1=q−2. The equivariant argument on
sixteenth powers then gives the annihilator

    M(m)=8(⌈2√m⌉+2)

for A^(3) modulo 2^m A. For m≤6 the order depth of any
component is already at most six.

Insert this M in the component-pair calculation for
A^(4). The resulting depth bound at the larger exponent e is

    f(e)=max(0,min(e,M(e))−max(0,e−M(e))).

Its maximum for 7≤e<600 is 301, attained at e=307.
In this range f(e)>254 is possible only for 255≤e≤513.
These finite claims can be checked with exact square roots:

```python
from math import isqrt

def depth(e):
    m = 8 * (isqrt(4 * e - 1) + 3)
    return max(0, min(e, m) - max(0, e - m))

assert max(map(depth, range(7, 600))) == depth(307) == 301
assert min(e for e in range(7, 600) if depth(e) > 254) == 255
assert max(e for e in range(7, 600) if depth(e) > 254) == 513
```

For e≥600 one has M(e)≤16√e+24<e, so
f(e)≤max(0,32√e+48−e). This bound is decreasing until it
reaches zero and is already below 254 at e=600.
Consequently 2^301 kills A^(4) in every case. If the
additive decomposition has no cyclic order of depth from
255 through 513, then 2^254 kills A^(4). The simultaneous
commutator-power and Lie-derived inclusion now gives
P^[7]=1 in this case, since 2(2^7−1)=254.

### The seven-step test only needs distinct summand pairs

The previous bound used the larger depth e_i to bound both
inputs. Retaining their actual depths gives, for e_i≥e_j,
the more precise bound

    max(0, min(e_i,M(e_i),e_j,M(e_j))
             − max(0,e_i−M(e_i))).

Use order depth at most e_j directly if e_j≤6. The
subtracted term still comes from moving the guaranteed
power of two in x_i across the bracket. A bracket between
two components of the same cyclic summand is zero by
bilinearity and alternation. Thus only pairs of *distinct*
summands need to pass the depth-254 test. If every such
pair passes, 2^254 kills A^(4), and P^[7]=1 follows as
before, even if an individual summand fails the earlier
one-exponent test.

In particular, at most one summand, counted with
multiplicity, can lie at a depth where f(e)>254 and
still satisfy a simple sufficient condition: all other
summands must have depth at most 254 or at least 514.
Pairs across the lower range pass because the smaller
input has order depth at most 254. Pairs reaching the
upper range pass by the bound on their larger exponent.
The exact exceptional depth set for the single-exponent
test is [255,481] ∪ [485,497] ∪ [507,513], obtained by
the finite square-root calculation above. The two-input
formula can also be evaluated directly on decompositions
with more than one summand in these intervals.

### The residual fourth derived ring is generated by exceptional pairs

Let K=A[2^254], an additive torsion ideal of A. In A/K
the image of A^(4) is generated additively by the surviving
summand-pair brackets. More precisely, for each cyclic
summand C_i take its subgroup B_i killed by 2^M(e_i),
or all of C_i for e_i≤6. The component calculation puts
A^(3) in the additive sum of these B_i. Each B_i is
cyclic, so the image of [B_i,B_j] in A/K is cyclic and
is generated by the bracket of fixed generators. Pairs
passing the depth-254 test have zero image.

Consequently the image of A^(4) lies in the additive
span of at most one element per failing distinct pair.
If there are at most two such pairs, this span is a
finite abelian 2-group generated by at most two elements.
Every subgroup, including the image of A^(4), also
has at most two additive generators. A Lie ring with
two additive generators u,v has cyclic derived subring,
generated by [u,v] by bilinearity and alternation.
Its second derived subring is therefore zero. Applying
this to the image of A^(4) gives A^(6)⊆K, and because
A^(7)⊆A^(6), the commutator-power formula gives P^[7]=1.

In particular, the seven-step bound allows up to two
cyclic summands in the exceptional depth set, counted
with multiplicity, since there is then at most one
failing distinct pair. More generally the same proof
applies if the finite list of surviving pair brackets
spans a group with at most two additive generators.

### The last two group derived steps are an exact Lie calculation

Put L=A^(4), which is killed by 2^301, and H=P^[5].
The simultaneous inclusion gives log(H)⊆2^62 L. Write
B for the additive span in L of the elements

    b(X,Y),   X,Y∈log(H).

Then the image of log(P^[6]) modulo 2^188 L is exactly
4B modulo that subgroup. Indeed on 2^62 L the BCH
law modulo 2^(3·62+2)L has only the central quadratic
correction 2b. Each commutator log is 4b(X,Y) there.
Those logs all lie in 2^126 L, where the product
is additive modulo 2^188 L. Thus generation by group
commutators gives precisely the stated additive span.

On 2^126 L the BCH law itself has only the central
quadratic correction, since 3·126+2>301. The seventh
derived group is therefore additive in logarithmic
coordinates and generated by 4b of pairs of logs from
P^[6]. Replacing either of those logs by another
representative modulo 2^188 L changes the bracket
by a multiple of 2^(188+126+2), which vanishes.
Consequently

    log(P^[7]) = 64 [B,B].

In particular P^[6] has class at most two and P^[7]
has exponent dividing 2^47. Equivalently, choose a
root in L under multiplication by 2^62 for each log
in H and let V be their additive span. Then
B=2^124[V,V], so P^[7]=1 precisely when
2^254[[V,V],[V,V]]=0. This criterion does not depend
on the root choices, as the exact unscaled calculation
uses only the logs in H.

### The seventh derived subgroup has bounded conjugation depth

Keep L=A^(4), with 2^301 L=0. It is an ideal of A, so
2^u L is an ideal for every u. The integral BCH law gives

    [exp(2^u L), exp(2^v A)] ⊆ exp(2^(u+v+2) L).

For the quotient by the ideal on the right, the
quadratic corrections in the two products agree after
exchanging the inputs, and every higher mixed term
vanishes because its coefficient is divisible by four
and it has a factor from each input. This proves the
inclusion without assuming that b is equivariant under
the quartic coefficient.

The logarithms of P^[7] lie in 2^254 L. Hence P^[7]
centralizes the 2^45-th power subgroup, since
254+45+2=301. Also every iterated commutator with an
arbitrary element of P gains two powers of two in L.
After 24 such commutators it vanishes. Thus P^[7]
lies in the 24th term of the upper central series of P,
regardless of the additive exponent of A itself.

On N=P^[7] the group law in logarithmic coordinates
is additive. The near-full fibre on Pj also yields a
full N-coset: when restricted to a coset of the
abelian normal subgroup N, the fourth-power test is
either empty or a fibre of an additive norm operator.
A proper nonempty fibre has density at most one half,
and averaging gives a coset with density greater than
one half. A passing representative of that coset has
fourth power one and acts on N by an additive operator
T with I+T+T²+T³=0. The remaining obstruction at step
seven therefore has bounded exponent, bounded
conjugation depth, and a full additive quartic action.

### A bounded-exponent, class-nine reduction for the seventh step

Let P have finite integral BCH coordinates as above and
shifted quartic density above 7/8. Set K=A[2^301] and let S
be the BCH subgroup on 2^30 K. Both are characteristic as
group subgroups: K is the set of elements killed by
the 2^301-th power map, and S is its 2^30-th power subgroup.
The mixed-order estimate and simultaneous group/Lie
commutator estimate give

    log(P^[4]) ⊆ 2^30 A^(4) ⊆ 2^30 K = log(S).

Therefore P^[7]⊆S^[3]. By density averaging over S-cosets,
there is a coset of S with passing density above 7/8.
Using a passing representative makes its coefficient act
on S with order dividing four and preserves that density.

This section S has exponent dividing 2^271 and nilpotency
class at most nine. In fact its lower central term γ_k lies
in the BCH subgroup on 2^(32k−2)K. For k=1 this is the
definition of S, and each commutation with S adds 32 to
the depth by the integral mixed-commutator calculation.
At k=10 the resulting depth is 318, beyond the exponent
of K. Moreover S^[3] lies in γ₈(S), so it is abelian and
lies in the second upper-central term of S.

A sufficient next result for the uniform seven-step bound
is therefore the vanishing of the third derived subgroup
under the near-full quartic hypothesis on these class-nine
sections of exponent at most 2^271. A general bound on
the exponent or class of P is unnecessary for that
reduction.

### The class-nine section has an exact degree-eight test

Continue with K=A[2^301] and S=exp(2^30 K). For eight
inputs X_i∈2^30 K, consider the logarithm of the balanced
third derived word on their exponentials. Its degree-eight
term is the balanced Lie bracket with ordinary BCH
bracket [X,Y]=4b(X,Y). The only possible degree-nine
terms arise by replacing the degree-two log of one bottom
commutator by its cubic term

    (1/2)[X+Y,[X,Y]].

Indeed a cubic correction at either higher level contributes
degree at least ten, and all terms of degree ten or more
vanish here. For the latter assertion, substitute the
integral rescaled BCH series and inverses into the group
word degree by degree. Every resulting term of degree
m carries 2^(30m), with a further factor four for mixed
commutator terms of degree at least ten. The factor four
also follows by reducing the BCH law modulo 4K: the
quadratic correction is symmetric there and higher
coefficients are multiples of four, so the commutator
series is identically zero modulo four as a formal word.
Thus even degree ten is killed by 2^301.

The cubic correction to a bottom pair can be produced
by replacing its two inputs by

    X + (1/2)[Y,X],    Y + (1/2)[X,Y]

inside its ordinary bracket. The extra degree-four term
from this replacement does not contribute to the final
logarithm. Both new inputs still belong to 2^30 K,
because the half-brackets are integral with bracket 4b.
Conversely make both corrections with opposite signs in
the inputs to the group word. Their degree-three terms
cancel, and the degree-eight Lie word is recovered exactly.

Consequently the set of third derived group-word
logarithms is the set of degree-eight Lie-word values.
Their logs add under multiplication, since they lie in
2^254 K. As the word values generate the derived
subgroups in both settings, this gives

    log(S^[3]) = 2^254 K^(3).

The remaining sufficient condition for seven steps is
therefore the additive annihilation of K^(3) by 2^254
in the characteristic torsion section. This identity
does not require the quartic coefficient to preserve
the Lie coordinates on S.

### The exact Lie test factors through exponent 2^47

Keep K=A[2^301] and let J=K[2^254]. The additive torsion
subgroup J is a Lie ideal of K by bilinearity. Its BCH
subgroup is characteristic in the BCH group on K, since
it is the set of elements whose 2^254-th power is one.
The Lie quotient Q=K/J has additive exponent dividing
2^47. The multiplication map u↦2^254 u identifies its
additive group with 2^254 K. Under this identification
the exact degree-eight calculation becomes

    log(S^[3]) ≅ (Q^(3), +).

Indeed the image of K^(3) under projection is Q^(3),
and multiplication by 2^254 has kernel exactly J.
The degree-eight logs add on S^[3], so the isomorphism
here is an isomorphism of additive groups.

The BCH group on Q also satisfies the near-full quartic
hypothesis with some coefficient of order dividing four.
First select a dense K-coset in Pj and choose a passing
representative, which normalizes K and its characteristic
subgroup J. Then pass to the quotient by J. All projection
fibres have the same size, and every passing element
projects to a passing element, so density cannot decrease.
Thus a third Lie derived ring calculation on an
exponent-2^47 quotient suffices for the seven-step test.
The coefficient action on this quotient is a group
automorphism; it can still fail to preserve the rescaled
Lie bracket.

### The quartic hypothesis on the small quotient alone is insufficient

The reduction to Q=K/K[2^254] must retain information
from its lift K. In fact there is an additive exponent-two
Lie ring with full shifted quartic in the BCH group but
with nonzero third Lie derived subring. Over the field
with two elements take a basis u,v,w and put

    b(u,v)=w,   b(v,w)=u,   b(w,u)=v.

Extend by alternation and bilinearity. Jacobi for three
different basis vectors has three zero summands, since
each inner bracket is the remaining basis vector.
With a repeated basis vector, the other two summands
cancel. This Lie ring is perfect because its three
basic brackets span it. Its BCH group for 4b is
elementary abelian: the correction 2b and all higher
integral coefficients vanish. Thus the identity
automorphism satisfies the full quartic norm while
the third Lie derived subring is the whole ring.

Even requiring exact order four for the coefficient
action would not suffice. Take the Lie direct sum with
an abelian (ℤ/8)^2 and act on that summand by the signed
swap (a,b)↦(−b,a), while fixing the perfect summand.
The additive quartic norm is zero on both factors and
the action has exact order four. A proof of the
seven-step bound via Q must therefore use its origin
as a deep torsion quotient of the near-full quartic
group, or retain information about the image of
P^[4] inside S.

### A uniform seven-step bound via recovered Lie operations

Work on the characteristic torsion subgroup with additive
coordinates K=A[2^301]. Set J=K[2^202] and Q=K/J.
Both correspond to characteristic group subgroups by
the intrinsic power maps. Every group automorphism f of
the BCH group on K induces a Lie automorphism of Q.

To prove this, use the intrinsic class-two congruence
formulas with r=100. Their modulus 2^(3r+2)K is zero,
so f preserves addition and b on B=2^101 K. The identity
f(2^101 X)=2^101 f(X) in BCH coordinates follows from
preservation of group powers. Additivity on B therefore
shows that f(X+Y)−f(X)−f(Y) is killed by 2^101, hence
belongs to J. For the bracket, equivariance on B gives

    2^202 f(b(X,Y))
      = f(b(2^101 X,2^101 Y))
      = b(2^101 f(X),2^101 f(Y))
      = 2^202 b(f(X),f(Y)).

The difference again belongs to J. Applying the same
argument to the inverse confirms the induced Lie
automorphism.

Choose a dense coset of the BCH group on K in the
original coefficient coset, and take a passing
representative. Its conjugation action on K has order
dividing four and induces the bracket-preserving action
just proved on Q. The quartic passing density on the
BCH group of Q is still above 7/8 by projection. The
sixteenth-power equivariant result now gives
(16Q)^(3)=0, or 2^32 Q^(3)=0 by eight-input scaling.
Hence 2^32 K^(3)⊆J, and 2^234 K^(3)=0.

In particular 2^254 K^(3)=0. The exact degree-eight
criterion gives S^[3]=1 on S=exp(2^30 K), while
P^[4]⊆S. Thus P^[7]=1 for every finite integral BCH
group in the near-full quartic setting, including
mixed additive orders and arbitrary original coefficient
actions. This uses the lift by recovering the bracket
on a larger quotient than the exponent-2^47 quotient
needed for the exact word test.

### A uniform five-step bound from quotient-by-quotient recovery

The torsion-quotient argument can be applied before the
mixed-order calculation, separately on each power
quotient. Write R=A/2^m A, for m≥7. Choose r and c+1
as the two nearest integers to half of q=⌈2√m⌉, with
c+1 the larger. Then (c+1)r≥m, and the bounded-class
words recover the Lie operations on 2^d R, with
d=r+c−1=q−2. In particular every automorphism of the
BCH group on R preserves addition and b on 2^d R.

As in the torsion-section proof, this yields a
Lie automorphism on R/R[2^(2d)]: apply the deep
operations to 2^d X and 2^d Y and use equivariance
of the power maps, then read the equalities modulo
the kernel of multiplication by 2^(2d). The
near-full quartic hypothesis transfers to this
quotient by projection. Its coefficient action is
now bracket-preserving, so the sixteenth-power
argument gives 2^32 times the third Lie derived
subring zero there. This yields the estimate

    2^M(m) A^(3) ⊆ 2^m A,    M(m)=2⌈2√m⌉+28.

Unlike scaling all eight inputs into a deep power
subgroup, quotient recovery loses only 2d in the
annihilator depth. For a larger cyclic exponent e
in a pair of components, the corresponding order
bound for their bracket is still

    f(e)=max(0,min(e,M(e))−max(0,e−M(e))).

For e≤6 the order depth is at most six. For 7≤e<100,
the exact maximum is 60, attained at e=60:

```python
from math import isqrt

def depth(e):
    m = 2 * (isqrt(4 * e - 1) + 1) + 28
    return max(0, min(e, m) - max(0, e - m))

assert max(map(depth, range(7, 100))) == depth(60) == 60
```

For e≥100, M(e)≤4√e+30<e. Thus
f(e)≤max(0,8√e+60−e), which is at most 40 at e=100
and decreases until zero. Therefore 2^60 annihilates
A^(4). The simultaneous commutator-power inclusion
puts log(P^[5]) in 2^62 A^(5), which is zero because
A^(5)⊆A^(4). We obtain dl(P)≤5 for every finite
integral BCH group with shifted quartic density
above 7/8, with arbitrary additive orders and
arbitrary original coefficient actions.

### The possible fourth derived subgroup is confined to a shorter band

With M(e)=2⌈2√e⌉+28, the mixed-order bracket depth
f(e) can exceed 30 only for 31≤e≤113. In fact e≤30
is immediate, and the exact calculation for the
remaining finite range is

```python
from math import isqrt

def depth(e):
    m = 2 * (isqrt(4 * e - 1) + 1) + 28
    return max(0, min(e, m) - max(0, e - m))

bad = [e for e in range(31, 128) if depth(e) > 30]
assert min(bad) == 31 and max(bad) == 113
```

For e≥128 the decreasing bound 8√e+60−e is already
below 30. Thus if no summand has order depth from
31 through 113, then 2^30 annihilates A^(4), and the
simultaneous commutator-power formula gives P^[4]=1.
The same conclusion holds when just one summand,
counted with multiplicity, lies in that interval.
As before, its self-pair gives zero by alternation,
and any pair with smaller depth at most 30 or larger
depth at least 114 is killed by 2^30.

Without this restriction P^[4] is contained in the
BCH subgroup on 2^30 A^(4), with exponent dividing
2^30 because 2^60 A^(4)=0. The mixed-commutator estimate
shows that P^[4] centralizes P^(2^28), and that it lies
in the fifteenth upper-central term of P. Indeed
28+30+2=60, and fifteen commutations with P add
thirty to the starting depth. The bound is uniform
even when the exponent of P is arbitrarily large.

### The fixed ideal lowers the fourth-derived exponent to 2^41

In the bracket-preserving finite BCH case, write I for
the Lie ideal of A generated by the θ-fixed subgroup.
The density argument gives 16A^θ=0, so 16I=0 by
bilinearity, even though I can be larger than A^θ.
On R=A/I the integral operator
N=1+θ+θ²+θ³ vanishes, since its image in A is fixed.

Extend R to ℤ₂[i] and put π=1+i. For each of the
three nontrivial fourth roots λ, apply the product
of θ−μ over the other two nontrivial roots μ.
Its image lies in the λ-eigenspace because N=0.
Its value on λ is the derivative of
(t+1)(t²+1) there, which is a unit times π² at −1
and a unit times π³ at ±i. Lagrange interpolation
for these three roots, after clearing denominators
by π³, shows that the sum of these eigenspaces
contains π³ R after scalar extension. This is a
polynomial identity over ℤ₂[i], so it also holds
with additive torsion.

Now form the external graded ring E using all four
eigenspaces of R. Its degree-zero image is killed
by four because N=0. The image of the graded ideal
generated by degree zero is also killed by four.
Modulo that ideal the depth-three grading theorem
applies. Thus four kills σ(E^(3)). Since σ(E)
contains π³ R, multilinearity gives
4π^24 R^(3)=0 after scalar extension. As π^24 is
a unit times 2^12, this says 2^14 R^(3)=0.
Lifting back through I gives 2^18 A^(3)=0.

Applying this equivariant estimate on the recovered
torsion quotient of each exponent-m power quotient
replaces M(m) by 2⌈2√m⌉+14. The same pair calculation
now bounds the fourth Lie derived subring by
exponent 2^41. For 7≤e<128 the exact maximum is 41
at e=43, using the previous square-root check with
m = 2 * (isqrt(4 * e - 1) + 1) + 14. For e≥128
the decreasing bound 8√e+32−e is already below 41.
The small exponents e≤6 are immediate.

The uniform derived-length bound is still five.
However P^[4] now has exponent dividing 2^11,
centralizes the 2^9-th power subgroup, and lies in
the sixth upper-central term, by starting at
2^30 A^(4) and using the new exponent cutoff 41.

### The fourth group derived subgroup is a bilinear image

Put V=A^(3) and L=[V,V]=A^(4). The fixed-ideal bound
gives 2^41 L=0, and H=P^[3] has logarithms in 2^14 V.
On 2^14 V the BCH product is exactly

    X*Y = X+Y+2b(X,Y).

Every bracket monomial of degree at least three has
a factor 2^42 and lies in L, so the higher terms
vanish. The quadratic correction is central in
this subgroup by the same calculation. In particular
H has class at most two and its commutator logarithms
are exactly 4b(X,Y).

Let W be the image of log(H) in 2^14 V/2^25 V.
This image is an additive subgroup because the
quadratic correction lies in 2^29 V. The rule
(X,Y)↦4b(X,Y) defines an alternating bilinear map
on W with values in 2^30 L. Changing a representative
by an element of 2^25 V changes the value by a
multiple of 2^(25+14+2)L, which is zero. Its image
on the additive exterior square is exactly

    log(P^[4]) = image(Λ²W → 2^30 L).

Indeed the commutator values generate P^[4] and
its multiplication is addition in these coordinates.
Thus the remaining four-step question reduces to
vanishing of a specific alternating form on an
additive group of exponent dividing 2^11. In
particular a cyclic W forces P^[4]=1, regardless of
the number of cyclic summands of A in the exceptional
exponent range.

### Intrinsic quartic constraints on the last commutator form

Let H=P^[3] and D=H′. The previous class-two calculation
puts D in the center of H and gives exponent at most
2^11 for D. The class-two commutator form

    B: H/Z(H) × H/Z(H) → D

is intrinsic. It is alternating and additive in each
argument, and H/Z(H) has exponent at most 2^11:
commuting a 2^11-th power with any element raises its
commutator to the 2^11-th power, hence gives the identity.
Thus this smaller intrinsic form also has image generating
D and tests its vanishing without reference to BCH logs.

Average the original quartic fibre over H-cosets and
choose a passing representative of a dense coset. Its
conjugation θ has order dividing four on H, and its
quartic norm is full on H by the class-two fibre gap.
Write T for the induced action on H/Z(H). For x,y∈H,
expand the full norm identity on xy and commute the
four y factors past the later x factors. The swapped
commutators are central. The separate norms of x and y
vanish, leaving the polarization identity

    Σ_(0≤i<j≤3) B(T^i ȳ,T^j x̄)=0.

For example, if H/Z(H) is generated additively by
elements on which T acts as either +1 or −1, then D
has exponent at most two. Apply the display to a pair
of these generators with signs μ and λ respectively.
The integer sum of μ^i λ^j over i<j is 6 for two plus
signs and is 2 or −2 in the other cases. Thus twice
each generating commutator is zero. This supplies a
conditional improvement over the exponent-2^11 bound
using only the coefficient action on the intrinsic
central quotient.

### The quartic polarization on eigenspaces

Extend the intrinsic commutator form B and its source
H/Z(H) to ℤ₂[i]. For eigenvectors x̄,ȳ of T with
eigenvalues λ,μ, respectively, polarization gives

    (λ + (1+μ)λ² + (1+μ+μ²)λ³) B(ȳ,x̄)=0.

The coefficient table, with μ indexing rows and λ
indexing columns in the order 1, −1, i, −i, is

    6       −2       −2−2i    −2+2i
    2       −2        0        0
    2+2i     0        0       −2−2i
    2−2i     0       −2+2i     0

Each nonzero entry divides four in ℤ₂[i]. In
particular brackets of opposite nontrivial fourth
roots, meaning λμ=1, are killed by four. The zero
entries leave only pairs of nontrivial eigenvalues
whose product is also nontrivial.

For example, suppose T²=−1 on H/Z(H), and each of
the two eigenspaces after scalar extension is
cyclic as a ℤ₂[i]-module. Their self-brackets vanish
by alternation. The operators T+i and T−i take
values in the two eigenspaces, and their difference
is 2i. Thus the sum of the eigenspaces contains
twice the whole extended central quotient. The
table gives four times B zero on that sum, so
sixteen times B is zero on the whole quotient.
Descent through the injective scalar extension
gives exponent at most sixteen for H′ in this
case, with no bound needed on the orders in the
individual eigenspaces.

### The zero polarization entries can support unbounded commutator order

The entries for pairs of equal primitive eigenvalues
cannot in general be replaced by an exponent bound
for class-two groups. For n≥3 let R=(ℤ/2^n)[i], take
the additive group L=R²⊕R, and define the central
alternating bracket by

    b((v,c),(w,d)) = (0,det(v,w)).

Give L its integral BCH law for 4b, which in this
class-two case is addition plus 2b. The map
θ(v,c)=(iv,−c) preserves b because det(iv,iw)=−det(v,w).
It has exact order four. Along the orbit of any element
the first coordinates are scalar multiples of the
same vector, so all pairwise brackets of the orbit
are zero. The sum of the four orbit elements is zero
on R² and on the central R. Hence θ satisfies the
full quartic norm on the whole group.

The commutator subgroup is the central 4R, because the
commutator log is 4b and every scalar occurs as a
determinant. The group is powerful, since 4R is
contained in the fourth-power subgroup. Its
commutator exponent is 2^(n−2), with no uniform bound
as n varies. Thus the fact that H=P^[3] is a
class-two group with full quartic after a choice of
coefficient does not by itself bound H′ independently
of its lift. The bound for H′ above uses its embedding
and derived depth in the original BCH group.

### An involution on the central quotient gives commutator exponent four

In the intrinsic class-two calculation, suppose T²=1
on V=H/Z(H). The full norm identity on H projects to
2(1+T)=0 on V. Let X and Y denote applying T to the
second and first argument of B, respectively. They
commute as operators on bilinear forms. With X²=Y²=1,
the polarization polynomial reduces to

    1+3X+Y+XY = (1+X)(1+Y)+2X.

Using 2X B=−2B yields the exact identity

    2B(y,x)=B((1+T)y,(1+T)x).

The image of 1+T is killed by two, so another doubling
gives 4B=0. Thus the fourth derived subgroup has
exponent at most four whenever the square of a passing
coefficient acts trivially on the intrinsic central
quotient of the third derived subgroup. The action
on the third derived subgroup itself need only have
order dividing four. If the image of 1+T is cyclic,
its self-brackets vanish and the exponent bound is
two. This recovers the case of a quotient generated
by plus and minus eigenspaces, for which the direct
pair calculation also gives exponent two.

### A bounded defect from an involution costs only its exponent

Keep the intrinsic commutator form B:V×V→D and the
full quartic coefficient action T. Suppose the image
of T²−1 on V is killed by 2^k. Pass to the additive
torsion quotients

    V₀=V/V[2^k],    D₀=D/D[2^k].

The form descends to these quotients: changing either
input by an element killed by 2^k changes the output
by an element killed by 2^k, by bilinearity. Its image
still generates D₀. On V₀ the coefficient squares to
the identity. The projected norm and polarization
identities remain valid for the descended form, so
the involution calculation gives 4D₀=0. Consequently
2^(k+2)D=0.

If the image of 1+T on V₀ is cyclic, the same
calculation gives 2D₀=0, improving the bound to
2^(k+1). This works by quotienting out the torsion
defect in both inputs at once. It does not require
scaling the two inputs separately, which would
give the weaker bound 2^(2k+2).

### The square-minus-one component forces near-inversion on its brackets

On the intrinsic central quotient V put
V₋=ker(T²+1). Let D₋ be the subgroup of the
commutator group D generated by B(V₋,V₋).
Write U for the coefficient action on D.
Equivariance gives U B(y,x)=B(Ty,Tx), so U²=1
on D₋. Polarization yields a stronger restriction.

For pairs in V₋, reduce its polynomial using
X²=Y²=−1, where X acts on the second argument
and Y on the first. The resulting relation is

    (X−1−Y−XY)B=0.

Applying polarization with the arguments swapped
and using alternation also gives
(Y−1−X−XY)B=0. Subtraction gives 2XB=2YB.
Multiplying by Y and using Y²=−1 then gives

    2(U+1)D₋=0.

Thus the coefficient acts by inversion on 2D₋,
even when the two primitive eigenspaces are not
cyclic and the commutator exponent is unbounded.
This is compatible with the earlier Gaussian
example, where the coefficient already inverts
the entire commutator subgroup.

For comparison, if y lies in ker(T²−1) and x
in V₋, the same polynomial reduces to
−(1+X)(1+Y). Hence cross brackets satisfy
B((1+T)y,(1+T)x)=0. These statements require
no eigenspace decomposition over an extension
of the scalars.

### A mixed-component criterion without scalar extension

Let V₊=ker(T²−1) and V₋=ker(T²+1) in the intrinsic
central quotient. Suppose T fixes V₊ pointwise and V₋
is cyclic as a module for ℤ₂[i], where i acts by T.
Then D has exponent at most sixteen. If V is the sum
of V₊ and V₋, the bound is four.

For pairs in V₊ the involution calculation gives
exponent at most four. For mixed pairs, the
polarization identity reduces to
B(2y,(1+T)x)=0 for y∈V₊ and x∈V₋. Replace x by
(1−T)x. Since T²=−1 on V₋, the resulting identity
is 4B(y,x)=0. For pairs in V₋, choose a module
generator v. The additive group V₋ is generated
by v and Tv, so its brackets are generated by
B(v,Tv). Evaluating the square-minus-one
polarization relation on the repeated input v
gives 2B(v,Tv)=0 by alternation.

Finally every 2v with v∈V is the sum of
(1+T²)v in V₊ and (1−T²)v in V₋. This gives
4D inside the sum of the three bracket subgroups
just bounded. Hence 16D=0, with 4D=0 when the
components already span V before doubling.

### Mixed quartic commutators can have arbitrarily large order

The pointwise-fixed condition on V₊ in the preceding
criterion matters. For n≥3 write R=(ℤ/2^n)[i], and use
the same class-two determinant Lie ring as above with
additive group R²⊕R, but act by

    θ((a,b),c)=((-a,ib),−ic).

The determinant scales by −i, so θ is an automorphism
of the Lie ring and the BCH group. Its linear quartic
sum is zero on both inputs and the center. For
v=(a,b), the only central correction to the group
norm has the scalar coefficient

    2 Σ_(0≤j<k≤3) ((−1)^j i^k − i^j (−1)^k)

multiplying ab. Both sums are zero, by the mixed
polarization entries or direct calculation. Hence the
full quartic identity holds again. The commutator
subgroup is central 4R, of exponent 2^(n−2).

Here the intrinsic central quotient is obtained from
R² by dividing each coordinate by its subgroup
killed by four, since the commutator is four times
the determinant. The second coordinate is a cyclic module with
T²=−1, while the first has T²=1 and may contribute
additional elements of order two to ker(T²+1).
The high-order mixed
brackets use the whole first coordinate, on which
the coefficient is −1, and the primitive action
on the second. Thus the mixed-pair channel is
independent of the equal-primitive-eigenvalue
channel.

### The two high-order channels account for the quotient up to exponent 32

Extend V, D, and B to ℤ₂[i]. In the full quartic
case N(T)=0 on V. Put π=1+i. The three-root
interpolation for (t+1)(t²+1) shows that the sum of
the −1, i, and −i eigenspaces contains π³V. This
uses an integral polynomial identity and holds even
when the eigenspaces intersect on torsion.

Let E be the additive subgroup of the extended D
generated by brackets between the −1 eigenspace and
either primitive eigenspace, together with the
self-brackets of each primitive eigenspace. These are
the unordered nontrivial eigenvalue pairs with zero
entries in the polarization table. All remaining
pairs among the three eigenspaces are killed by
π³: the −1 self-pair is killed by 2, and the mixed
primitive pair is killed by 2(1+i) or 2(1−i).
By bilinearity, brackets of pairs of elements of
π³V generate π⁶D and expand into the listed pairs.
Consequently

    π⁹ D ⊆ E.

In particular the quotient of the extended
commutator group by these two channels has exponent
dividing 32, since 2^5 is a unit multiple of π^10.
If those two bracket channels vanish, the exponent
of the original commutator group is also at most 32
by injectivity of scalar extension. The two
class-two constructions above independently show
that neither channel may be discarded in general.

### A polynomial certificate lowers the channel remainder to exponent eight

Keep the quotient D/E after scalar extension, with E
generated by the two allowed bracket channels. Let
X and Y act on the two arguments of its bilinear form
and put A(t)=t²+1, f(t)=(t+1)A(t). The full norm
gives f(X)=f(Y)=0 on the form, and polarization
gives P=0, where

    P = X + (1+Y)X² + (1+Y+Y²)X³.

Three further polynomials act by zero on the form:

    Qₓ = 2 A(X)(Y+1),
    Qᵧ = 2 A(Y)(X+1),
    R = 2(X+1)(Y+1)(XY−1).

Indeed A(T) takes values in the −1 eigenspace, and
(T+1)(T±i) take values in the primitive eigenspaces.
Adding the two primitive operators gives 2T(T+1).
The mixed generators of E therefore kill YQₓ and
XQᵧ, and Y and X are invertible. Adding the two
products of matching primitive operators gives R,
which the primitive self-bracket generators of E kill.

Reduce the following expression using f(X)=f(Y)=0:

    (14−14Y)P + (−7−Y)Qₓ + (9−X)Qᵧ + YR
      = 8 − 32(1+Y+XY+X²+X²Y+X²Y²).

The identity is an integer polynomial calculation.
The previous bound gives 32(D/E)=0, so its right
side acts as multiplication by eight on the bilinear
form. Its left side acts as zero. The image of the
form generates D/E, proving that this quotient has
exponent at most eight.

### The polynomial relations alone do not force exponent four

There is a finite additive certificate that the previous
exponent-eight result cannot be improved to four using
only those polynomial identities, even if the allowed
eigenspace generators are imposed individually. Work
over S=(ℤ/8)[i] in S[X,Y]/(f(X),f(Y)), with
f(t)=(t+1)(t²+1). The nine monomials X^aY^b
for 0≤a,b≤2 form an S-basis. Let the following
ℤ/8-linear functional act on the real coefficients,
then on the imaginary coefficients, in lexicographic
order of (a,b):

    (1,4,7,0,1,4,1,6,7, 6,1,2,3,6,1,0,1,0).

It annihilates the ideal generated by P(X,Y),
P(Y,X), and p_λ(X)p_μ(Y) for
λ,μ∈{−1,i,−i} with λμ≠1, where
p_λ(t)=∏_(ν≠λ)(t−ν) over these three roots.
To check the certificate, multiply each of the
eight generators by X^aY^b and iX^aY^b in the
specified ranges and reduce X³ and Y³ using
t³=−t²−t−1. All 144 dot products with the
displayed vector are zero modulo eight.
The functional takes 1 to 1 and 4 to 4, so
4 is nonzero modulo that ideal.

This is a limitation on the polynomial certificate.
The quotient of a group commutator form by the
actual eigenspace brackets can have additional
relations, because torsion eigenspaces can be
larger than the images of their polynomial
projectors. A group realizing this algebraic
obstruction would need to control those additional
eigenvectors.

### A class-two group realizes the exponent-eight remainder

Use S=(ℤ/8)[i] and the polynomial quotient C from the
preceding certificate. Put M=S[t]/(f(t)). On the set
M×M×C define a group law by

    (a,b,c)(a′,b′,c′) = (a+a′, b+b′, c+c′+a(X)b′(Y)).

The displayed correction is bilinear, so this is a
class-two central extension. Its commutator subgroup
is all of C, since the cross products generate C.
The coefficient acts by (a,b,c)↦(ta,tb,XYc).
This preserves the group law and has fourth power
one. Its quartic norm has linear sums f(t) and
f(XY), both zero: the latter follows because
f(X)f(Y)=f(XY)+P(X,Y)+P(Y,X). The central correction
in the norm is a(X)b(Y) times the polarization sum,
which vanishes in C. Thus the group has a full
shifted quartic.

In the intrinsic central quotient each copy of M
is divided by the kernel of its inclusion into C
as polynomials in X or Y. Indeed the radical on
either side consists exactly of polynomials with
zero image in C, as can be tested by pairing with 1.
Compute the λ-eigenvectors in these quotients by
testing (t−λ)v in that kernel. The accompanying
checker enumerates the additive lifts using two
three-coordinate halves over ℤ/8. It verifies
that the earlier linear functional on C also
kills all products of these lifted eigenvectors
in the two allowed bracket families. By linearity
it annihilates their whole span, while taking 1
to 1 modulo eight.

For the additional scalar extension in the definition
of E, use the multiplication map from the extension
back to the Gaussian modules already present in this
example. It commutes with the coefficient and sends
each extended eigenspace into the corresponding
eigenspace tested by the checker. The functional
composed with this map therefore kills E, and the
class of 1 in the commutator remainder has order
eight. This shows sharpness for the intrinsic
class-two problem. It does not assert that this group
occurs as the third derived subgroup of a powerful
group with near-full quartic.

### The sharp class-two example can be made powerful

Let C be the commutator group of the exponent-eight
example, and U its coefficient action. Its quartic
additive norm is zero. Let L be the finite set of
additive homomorphisms C→ℤ/8. For each ℓ∈L take a copy
of the augmentation subgroup

    J = {(z₀,z₁,z₂,z₃)∈(ℤ/32)^4 : Σ zⱼ=0}.

On C*=∏_(ℓ∈L) J let U* act by cyclically shifting
the four entries in each factor. Its norm is zero
because all coordinate sums are zero. The map

    ι(c)_(ℓ,j) = 4 ℓ(U^j c)  in ℤ/32

lands in C*, is equivariant, and is injective.
For injectivity, the homomorphisms into ℤ/8
separate points of any finite abelian group of
exponent dividing eight, by cyclic decomposition.
Moreover ι(C)⊆4C*. In each factor, divide the entries
by four modulo eight, then lift them modulo 32.
Their sum is divisible by eight and can be made
zero by adjusting one lift by a multiple of eight.

Replace C by C* in the group law
(a,b,c)(a′,b′,c′)=(a+a′,b+b′,c+c′+ι(a(X)b′(Y))).
The same bilinear calculation proves associativity.
The coefficient (a,b,c)↦(ta,tb,U*c) still gives a
full shifted quartic, because the old polarized
correction maps through ι, and the new center has
zero quartic norm. The derived subgroup is precisely
ι(C) and is contained in the fourth-power subgroup:
its elements are fourth powers of elements of the
central C*. Hence this is a finite powerful 2-group.

The intrinsic central quotient is unchanged because
ι is injective, and the commutator pairing is the old
pairing followed by ι. Scalar extension preserves the
injection. Thus the remainder after removing the two
eigenvalue bracket families still has exponent eight.
This realizes sharpness within powerful class-two
groups. The construction does not place the example
at a prescribed derived depth of a larger group.

### Central inflation transfers split class-two examples at any exponent

The construction works uniformly for a split bilinear
class-two group V×W×C over finite abelian 2-groups.
Write its correction as b(v,w′) and suppose the
coefficient acts separately on V, W and C, has order
dividing four, and satisfies the full quartic norm.
In particular its action U on C satisfies N(U)=0.

If C has exponent dividing 2^e, take one augmentation
subgroup of (ℤ/2^(e+2))⁴ per homomorphism
ℓ:C→ℤ/2^e. The same orbit map
c↦(4ℓ(U^j c)) embeds C equivariantly into the fourth
multiples of the enlarged center, whose norm is zero.
Composing b with this injection preserves the full
quartic and makes the group powerful. It preserves
the intrinsic central quotient and identifies the
old commutator subgroup with the new one, with their
full coefficient actions and pairings. Accordingly
all eigenspace bracket quotients are preserved, not
just the particular exponent-eight remainder.

This gives a direct test for arguments using only
the last class-two commutator form. A restriction
deduced from powerfulness alone must already hold
for these split bilinear examples, because the
enlargement changes neither the central quotient
nor the form. It can change the power subgroups
and does not preserve the position of the
class-two group inside a larger derived series.

### Primitive high-order commutators occur one derived step deeper

For n≥7 put R=ℤ/2^n, let V=W=R², and define the
cross pairing

    b(v,w)=v₁w₂+v₂w₁.

Take the central extension H on V×W×R with product
correction 4b(v,w′). Let a cyclic group ⟨t⟩ act on
both V and W by D=diag(5,5⁻¹) and trivially on the
center, with t of the order of D. The pairing is
D-invariant. Put G=H⋊⟨t⟩. On H define the coefficient
by the signed swap J(v₁,v₂)=(−v₂,v₁) on both inputs,
and negation on the center. This respects the
product since b(Jv,Jw)=−b(v,w). Extend the coefficient
by t↦t⁻¹, using JDJ⁻¹=D⁻¹.

In the quartic norm on G the t-coordinates cancel.
For a fixed t-coordinate k, the four H factors can
be collected as successive powers of a coefficient
action with input operator R₀=D^k J or its conjugate
and central operator −1. In either convention
R₀²=−1 and b(R₀v,R₀w)=−b(v,w). The linear sums
vanish. The central correction is four times
b(v,R₀w)−b(R₀v,w), obtained by summing the six
ordered pairs from v,R₀v,−v,−R₀v and the analogous
w list. This difference is zero: apply
b(R₀v,R₀w)=−b(v,w) with w replaced by −R₀w.
Thus the coefficient gives a full shifted quartic.

The group is powerful. Commutators within H lie in
central 4R, and commutators with t have input
coordinates in 4V and 4W. Each of these three
coordinate subgroups is contained in G⁴ by taking
fourth powers on a single coordinate. Moreover G′
contains 4V and 4W, because both entries of D−1
have valuation two. It follows that G″ contains
the central 64R, by evaluating 4b on those
subgroups. The reverse inclusion holds since the
inputs of G′ lie in 4V and 4W, so G″=64R and G
has derived length exactly three. The commutators
at this derived step have unbounded order as n
increases. On the input coordinates of G′ the
coefficient square is inversion, so this realizes
the primitive bracket mechanism inside a derived
subgroup. It does not realize the exponent-eight
remainder there, or reach derived length four.

### A restriction on the inverted cyclic extension for mixed brackets

In a cyclic extension of a split bilinear group, let D
be the operator of t on an abelian input module V,
and assume (D−1)V⊆4V as in the powerful construction.
Suppose the quartic coefficient inverts t and acts
by the scalar −1 on V. Compatibility forces D²=1 on
this module: conjugating D by the scalar leaves it
fixed, while inverting t gives D⁻¹. Thus the
displacements from t in V have exponent at most
two. Indeed, writing F=D−1 gives 2F+F²=0 and
F²V⊆4FV. It follows that 2FV⊆4FV, and finiteness
gives 2FV=0.

More generally if D^(2^a)=1 for a≥1 and FV⊆4V,
then 2^a FV=0. The binomial expansion gives

    2^a F = −Σ_(j=2)^(2^a) binom(2^a,j) F^j.

Here F^jV⊆4^(j−1)FV and
v₂(binom(2^a,j))≥a−v₂(j), by the identity relating
it to binom(2^a−1,j−1). Every term on the right
therefore maps into 2^(a+1)FV. Iterate as before.

In particular, an inverted cyclic extension with a
scalar minus-one action on one input cannot use its
outer displacements to generate high-order mixed
brackets in the first derived subgroup. The pairing
with that input is killed by two there. This is a
restriction on the extension mechanism, while the
split class-two mixed examples still give unbounded
orders before taking a derived subgroup.

### The mixed restriction extends to noncyclic outer groups

Let an outer group K act on an abelian input module V
by ρ, with (ρ(k)−1)V⊆4V for all k. Suppose its
coefficient automorphism α satisfies the full quartic
norm on K. On V let T be the corresponding coefficient
operator, so Tρ(k)T⁻¹=ρ(α(k)). If T commutes with the
image of ρ, projecting the quartic equation from K
gives ρ(k)^4=1, since the four images of the successive
α-iterates are equal. The binomial displacement bound
then gives 4(ρ(k)−1)V=0 for every k. This needs no
commutativity assumption on K.

More generally, suppose T has full additive quartic
norm on V and T²=1 there. Then 2(T+1)V=0, so T is
the scalar −1 on V/V[2]. This quotient is invariant
under all the module automorphisms, and the previous
argument applies to the induced action. Thus every
outer displacement on V is killed by eight. The
same conclusion holds on any outer-invariant input
component where T²=1 and the full additive norm holds.

Consequently, making the outer group noncyclic does
not by itself produce high-order mixed brackets in
the first derived subgroup of these split extensions.
One needs an outer action that mixes the square-one
and square-minus-one components, or a mechanism in
which the high-order input is not supplied by an
outer displacement on the square-one module.

### Independent one-sided shears cannot lift the mixed channel

There is a further restriction on the simplest mixing
extension. Work over ℤ₂[i] and label a coefficient
eigenspace by its exponent modulo four, so grade g
means eigenvalue i^g. Let b:V×W→C be the equivariant
bilinear pairing of a split extension, and assume the
coefficient has full additive quartic norm on C. Thus
a fixed element of C is killed by four.

Suppose two outer elements act independently: s acts
on V by 1+F and trivially on W, while t acts on W by
1+G and trivially on V. Let v and w be homogeneous
inputs of nonzero grades a,b. Suppose Fv has grade 2
and Gw has grade 1, the target grades for a mixed
bracket. Assume the displacements change both grades,
so a is 1 or 3 and b is 2 or 3. Equivariance under the
outer actions gives

    (ρ_C(s)−1)b(v,w)=b(Fv,w),
    (ρ_C(t)−1)b(v,w)=b(v,Gw).

The same formulas apply with one input already
displaced. Among the three brackets on the right
and their common source b(v,w), at least one of
b(Fv,w), b(v,Gw), b(v,w) is fixed by the coefficient.
If b=2 then b(Fv,w) has grade zero. If a=3 then
b(v,Gw) has grade zero. In the remaining case
a=1 and b=3, so b(v,w) has grade zero. Applying the
remaining outer displacements transports that
bracket to b(Fv,Gw), and preserves its order bound.
Hence 4b(Fv,Gw)=0.

The same statement for target grades 2 and 3 follows
by exchanging the primitive roots. Thus independent
one-sided shears that change both input grades do
not produce high-order mixed commutators one derived
step deeper. The conclusion uses independence of
the input actions, so a coupled action on both
inputs is still a possible construction route.

### Coupled square-zero shears still bound the mixed bracket

The independence hypothesis in the preceding calculation
can be removed if the displacements on both modules
square to zero. Let a single outer element act by
1+F on V and 1+G on W, with F²=G²=0. Write S for its
action on the values of b and set

    z=b(v,w),  p=b(Fv,w),  q=b(v,Gw),  c=b(Fv,Gw).

Equivariance and the square-zero conditions give

    (S−1)z=p+q+c,  (S−1)p=(S−1)q=c,  (S−1)c=0.

For target grades 2 and 1, keep the same nonzero
source-grade conditions as above. If b, the source
grade of w, is 2 then p has grade zero and is killed
by four. Since c=(S−1)p, the same bound holds for c.
If the source grade of v is 3, apply the same
argument to q. In the remaining case the source
grades are 1 and 3, so z has grade zero. Now
(S−1)²z=2c, and 4z=0 gives 8c=0.

Thus even coupled square-zero shears can contribute
only bounded-order mixed brackets after an outer
displacement in both inputs. For target grades 2
and 3 the same proof exchanges the primitive roots.
To escape this argument with a coupled operator,
at least one of the two displacement maps must
have a nonzero second iterate, or the assumptions
on the source grades must change.

### A common homogeneous shift does not need square-zero shears

Suppose a coupled outer displacement F,G has the same
nonzero grade h in both inputs, meaning that each
raises the relevant coefficient grade by h modulo
four. Keep the assumption that the additive quartic
norm is full on both input modules and on the
pairing module. In particular every grade-zero
element in any of the three modules is killed by four.

For target grades 2 and 1, the only way to have both
source grades nonzero is h=3, with source grades
3 and 2. Indeed h=1 gives a grade-zero second
source and h=2 gives a grade-zero first source.
In the remaining case G²w has grade zero, and so
does q=b(v,Gw). For the action S of the same outer
element on the pairing module, equivariance gives

    (S−1)q = b(Fv,Gw) + b(v,G²w) + b(Fv,G²w).

The left side is killed by four since q is. The
last two terms are also killed by four since G²w
is. Hence 4b(Fv,Gw)=0 without assuming either
displacement is square-zero. Exchanging the
primitive grades gives the same conclusion for
target grades 2 and 3. A coupled homogeneous model
with nonzero source grades must therefore have
different shifts on its two input modules to
produce a mixed commutator of unbounded order.

### Coefficient conjugates separate different homogeneous shifts

Continue with a coupled outer element acting as 1+F
and 1+G, and suppose F and G have different nonzero
grades h and k as operators. Its four coefficient
conjugates act on the two modules as

    1+i^(jh)F,    1+i^(jk)G,    0≤j≤3.

Write S_j for their actions on the pairing module.
For any inputs u,v, equivariance gives the exact
expansion

    (S_j−1)b(u,v) =
      i^(jh)b(Fu,v) + i^(jk)b(u,Gv)
      + i^(j(h+k))b(Fu,Gv).

The three frequencies h,k,h+k are distinct modulo
four, since h and k are different and nonzero.
Thus multiplying by the inverse phase for any
one frequency and summing over j isolates four
times that pairing, without requiring division.

For nonzero source grades and target grades 2 and
1, one of z=b(v,w), p=b(Fv,w), q=b(v,Gw) is
coefficient-fixed as in the independent-shear
argument. If z is fixed then 4z=0. Apply the
frequency h+k extraction to (S_j−1)z to obtain
16b(Fv,Gw)=0. If p is fixed, use the same expansion
with inputs Fv,w and isolate frequency k.
If q is fixed, use v,Gw and isolate h. Each
case gives the same bound. The proof for target
grades 2 and 3 exchanges the primitive grades.

Together with the common-shift case, this rules out
unbounded order for these mixed brackets when a
single coupled outer displacement acts homogeneously
on each input module. A general outer action may
have displacements with several nonzero grade
components, so the extraction here does not settle
the general powerful-group question.

### A graded outer Lie algebra rules out mixed pairings after two displacements

There is a Lie version of the mixed-channel obstruction
that allows general inhomogeneous outer actions. Work
over a characteristic-zero field containing i, with
grades modulo four. Let an outer Lie algebra g act on
the graded modules V, W and C and preserve their
pairing b in the derivation sense. Assume the
coefficient grading respects the actions, that
g_0=V_0=W_0=C_0=0, and that b is graded. These zero
conditions are necessary for the torsion-free Lie
model with a full additive quartic norm. The claim is

    b((gV)_2,(gW)_1)=b((gV)_2,(gW)_3)=0.

For the first equality take homogeneous v,w and
X∈g_h, Y∈g_k with Xv in grade 2 and Yw in grade 1.
The only source grades are a∈{1,3} for v and
b∈{2,3} for w, since g_0=0. Write

    z=b(v,w),  p=b(Xv,w),  q=b(v,Yw),  c=b(Xv,Yw).

If a=3, then q has grade zero. Apply X to q and use
equivariance to obtain c+b(v,XYw)=0. Here XYw has
grade 1+h=0, since h=3, so c=0. If a=1 and b=2,
then p has grade zero. Apply Y to p to get
c+b(YXv,w)=0. Now h=1 and k=3, so [Y,X] belongs
to g_0 and vanishes. Also Yv has grade zero.
Thus YXv=XYv=0, and again c=0.

For a=1 and b=3, one has h=1 and k=2. Both z
and Xw are zero by their grades. Apply X to z
and get p=0, then apply Y to p. This again gives
c+b(YXv,w)=0, and YXv has grade zero. Replacing
i by its inverse proves the second equality.

The spans gV and gW are invariant under g. In a
finite-dimensional 2-adic Lie representation with
convergent exponentials, the displacement exp(X)−1
maps into gV or gW respectively, by the power
series and closedness of the finite-dimensional
subspaces. The mixed pairing therefore vanishes
for these exponential displacements in the
torsion-free graded model. The bracket relation
[g_3,g_1]=0 is what eliminates the source grades
1 and 2 even when the individual outer
displacements are inhomogeneous. An integral
version still needs uniform control of the
denominators in recovering the outer Lie
operators and of the grade-zero torsion.

The same calculation works in a genuinely graded
torsion module without dividing by the quartic order.
If one integer M kills V_0, W_0 and C_0 and kills the
action of g_0 on V and W, then M kills both mixed
pairing images. If a source or a shift has grade zero,
its contribution is already killed by M. In the
remaining cases multiply the displayed derivation
identities by M wherever a grade-zero term was
discarded. For a=1 and b=3 the identity
p=Xz−b(v,Xw) first gives Mp=0, and applying Y gives
the desired bound directly. For a=1 and b=2 both
XYv and [Y,X]v are killed by M, so the two uses of
the bound cost only one factor of M. In particular
a graded Lie model with all the relevant grade-zero
parts killed by four has mixed pairing exponent
at most four on the two displacement spans.

### Finite interpolation bounds mixed displacement order in split congruence models

Let V,W,C be finite free graded modules over
R=ℤ₂[i]/2ⁿ with n≥3, with grade zero absent, and
let b be their graded equivariant pairing. Suppose
an outer group K with a full quartic coefficient
acts compatibly on all three modules by matrices
congruent to the identity modulo four. Assume
the coefficient on each module acts by i^a in
grade a. Put d=n−2 and L=⌊log₂ d⌋. Then the two
mixed pairings of projected displacement spans
have exponent at most 2^(2L+4), uniformly in the
ranks of the modules.

Lift each representation matrix of each chosen
element to a matrix in 1+4 Mat(ℤ₂[i]), and take
its logarithm A. This is possible in homogeneous
bases; no assumption that the lifts form a group
is needed. The logarithm is divisible by four,
and reduction modulo 2ⁿ of exp(tA) is the action
of the t-th power for integral t. In a product of
finitely many such exponentials, each involving
a single variable t or s and allowing negative
signs, a term of total degree j>0 is divisible by
2^(j+1). Indeed the numerator has valuation at
least 2j, and the denominator is a product of
factorials of sum j with valuation at most j−1.
Hence truncation at degree d preserves all
integer evaluations modulo 2ⁿ.

For a polynomial P of degree at most d, the
derivative at zero is

    P′(0) = Σ_(j=1)^d (−1)^(j−1) Δ^j P(0)/j,

by the Newton basis. If the integer evaluations
are zero modulo 2ⁿ, this derivative vanishes
modulo 2^(n−L). For the mixed first derivative
in two variables, use the Newton basis in each
variable. This costs at most 2L powers of two.
The same reasoning applies to matrices and
pairings coordinatewise.

Apply the one-variable test to the equivariance
identity for integer powers of an outer element.
Its derivative states that the three logarithm
operators obey the pairing derivation identity
modulo 2^(n−L). Projecting at the appropriate
grade for homogeneous inputs gives the same
identity for each homogeneous operator component.
Apply the test also to the full quartic product
of the powers of an outer element. Its derivative
is the sum of the four coefficient conjugates of
the logarithm. This sum is four times its grade-zero
component, so that component vanishes modulo
2^(n−L−2) when the exponent is positive.

For two logarithms A and B use the quartic product
of the group commutator word of the s-th and
t-th powers of their elements. In a lift this
commutator is exp(sA) exp(tB) exp(−sA) exp(−tB).
It has no positive pure terms and its coefficient
of st is [A,B]. Thus the mixed derivative of
the quartic product is four times the grade-zero
component of [A,B], and this component is zero
modulo 2^(n−2L−2). Repeat with each of the four
coefficient conjugates of A and multiply the
four resulting identities by the inverse phase
of a chosen grade h before summing. The result
isolates four times [A_h,B_(-h)]. Hence this
individual commutator vanishes modulo
2^(n−2L−4) whenever that exponent is positive.

Work now modulo 2^max(0,n−2L−4). All identities
used in the graded Lie calculation are valid
there: homogeneous logarithms obey the derivation
identity, their grade-zero components vanish,
and opposite-grade logarithms commute. Therefore
the mixed pairings vanish for the projected
logarithmic displacement spans. Actual group
displacements are contained in those spans,
since exp(A)−1=A E(A), where
E(A)=Σ_(j≥0) A^j/(j+1)! is an integral matrix.
This proves the claimed exponent bound in R.
The argument controls the loss by logarithmic
interpolation in the common exponent depth.
It does not yet bound it independently of n or
handle nonsplit input modules.

### A rank bound makes the interpolation loss independent of exponent

In the same split congruence models, assume V,W,C
each have rank at most r, with r≥1. The mixed pairing
exponent is at most 2^(4+16⌈log₂ r⌉), independent
of the common exponent depth n. This follows by
replacing polynomial truncation with the
Cayley–Hamilton recurrence for tensor powers.

Here is the one-variable estimate. Let M be a
D-by-D integral matrix congruent to 1 modulo
four, put N=M−1, and suppose an integral linear
functional Φ satisfies Φ(M^t)=constant modulo 2ⁿ
for all nonnegative integers t. Then a_k=Φ(N^k)
is divisible by 2ⁿ for every k≥1 by the binomial
finite difference. The coefficient of X^(D−j)
in the characteristic polynomial of N is
divisible by 4^j, since it is a sum of j-by-j
principal minors. Applying Cayley–Hamilton to
N^k for k>D and inducting from a_1 through a_D
gives

    a_k ∈ 2ⁿ 4^max(0,k−D) ℤ₂[i].

In Φ(log M)=Σ_(k≥1)(−1)^(k−1)a_k/k this loses at
most ⌊log₂ D⌋ powers of two. Indeed if k>D then
v₂(k)≤⌊log₂ D⌋+(k−D), while the extra divisibility
has depth 2(k−D). The same recurrence applies
in each variable of a bilinear functional
Φ(M_s^s,M_t^t). If the evaluations are constant
modulo 2ⁿ, then all mixed differences with
indices k,l≥1 are divisible by 2ⁿ. Applying
the two recurrences adds the two extra depths,
so Φ(log M_s,log M_t) loses at most
⌊log₂ D_s⌋+⌊log₂ D_t⌋.

An entry of a matrix word in integer powers is
an integral linear contraction of the tensor
product of the powered factors. Factors sharing
one variable use the tensor product of their
unpowered matrices as M. Negative powers in
the word are represented by using inverse
matrices as unpowered factors. Reordering
tensor slots by variable only changes the
contraction. Derivatives at zero computed
from these tensor matrix logarithms agree
with the same derivatives of the matrix
word of exponentials, by differentiating
at the identity.

The derivation test above uses a direct sum of
the action on C and the tensor action on V⊗W,
of dimension at most r+r². The quartic norm
test for a single outer element uses four
factors, of tensor dimension at most r⁴.
The quartic product of commutators uses eight
factors of each variable, giving two tensor
dimensions at most r⁸. Thus the mixed
derivative in the commutator test loses
at most 16⌈log₂ r⌉ powers of two. The two
Fourier extractions lose another four.
The one-variable derivation and grade-zero
tests fit the same total bound, including
r=1. The preceding mixed-channel proof
therefore goes through with modulus
2^max(0,n−4−16⌈log₂ r⌉).

Taking the smaller of this rank-based bound
and the polynomial interpolation bound
controls either unbounded rank or unbounded
exponent separately. This still leaves the
case where both parameters grow, as well as
modules without a split free presentation.

### Bounded displacement nilpotence gives a rank-free uniform bound

In the same split congruence models, assume that
on V,W,C each outer action matrix M satisfies
(M−1)^d=0 modulo 2^(n−e), for fixed d≥2 and
0≤e<n. Then the mixed pairing of projected outer
displacement spans is killed by

    2^(e+4+2⌊log₂(8(d−1))⌋).

This bound has no dependence on the ranks or n.
For example d=2 and e=0 give exponent at most
2^10, allowing all coefficient grades to occur
in an individual square-zero displacement.

To prove this, lift M to a matrix in 1+4 Mat as
before, write N=M−1, and use the polynomial

    P_M(t)=Σ_(0≤j<d) binom(t,j) N^j.

For nonnegative integer t it agrees with M^t
modulo 2^(n−e), by the binomial theorem and the
hypothesis on N^d. Its coefficients are integral,
since N is divisible by four. Inverse matrices
satisfy the same hypothesis because their
displacement is −N M⁻¹. The derivative
P_M′(0) is the corresponding truncation of
log M. The omitted term N^j/j for j≥d has
valuation at least n−e+2(j−d)−v₂(j).
This is at least n−e−⌊log₂ d⌋, since
v₂(d+s)≤⌊log₂ d⌋+s for s≥0.

In the integer-power derivation and quartic norm
tests replace every factor by P_M. Their degrees
are at most 2(d−1) and 4(d−1) respectively.
For the quartic commutator test the degree in
each variable is at most 8(d−1). All their
integer evaluations still give the required
identities modulo 2^(n−e). The Newton derivative
estimate gives losses at most the floor binary
logarithms of these degrees, summed for the
mixed derivative. Replacing the derivatives
P_M′(0) by the full logarithms loses at most
⌊log₂ d⌋ relative to n−e, already within those
budgets. In the mixed first derivative each
term uses at most one first derivative in each
variable, with all other factors evaluated at
zero. Thus replacing both derivatives obeys
the same estimate because both derivatives
are integral.

The two coefficient extractions cost four more
powers of two in the commutator estimate. The
graded mixed-pairing calculation then applies
modulo 2^(n−e−4−2⌊log₂(8(d−1))⌋) when this
is a positive depth. If the exponent in the
claimed bound already exceeds n the assertion
is automatic. Thus a counterexample to uniform
mixed-order bounds in the split setting would
have to escape bounded nilpotence of the
outer displacement matrices even after
discarding any fixed number of top bits.

### Logarithmic equivariance is exact on divisible endomorphisms

The pairing derivation does not need interpolation
when the action differences are divisible by four
in the endomorphism rings. This includes the split
free modules above, and also mixed-order modules
if the endomorphisms themselves admit that division.
Write an action T as 1+4D and define intrinsically

    log T = Σ_(j≥1) (−1)^(j−1) (4^j/j) D^j.

The coefficients are 2-adic integers divisible
by four and tending to zero. If a different
endomorphism D′ satisfies 4D′=4D, telescoping
the difference of the powers gives
4(D^j−D′^j)=0. Thus the series is independent
of the chosen division.

For an intertwining linear map B with
B(1+4D)=(1+4E)B, one has
4(BD−EB)=0. Telescoping again gives
4(BD^j−E^j B)=0 for all j. Multiplication by
4^j/j and summation prove

    B log(1+4D) = log(1+4E) B

exactly. Apply this to the map from V⊗W induced
by b, with tensor action T_V⊗T_W and output
action T_C. For the two tensor factors T_V⊗1 and
1⊗T_W the divided displacements D_V⊗1 and
1⊗D_W commute exactly, so their logarithms
add by the formal two-variable identity. All
the substituted series are integral and converge. Therefore
the pairing derivation identity holds at the
full finite exponent without loss. In a split
grading, projection on homogeneous inputs
gives every homogeneous derivation identity
exactly as well.

The logarithmic losses remaining in the
finite congruence proof all come from the
quartic relation and the opposite-grade
commutator test. Scalar interpolation alone
can genuinely lose an unbounded number of
powers of two. Take k=2^s and a single
nilpotent Jordan shift J of size k+1, and
let M=1+4J. The corner entry of M^t is
4^k binom(t,k), divisible by 2^(2k) for
all nonnegative integers t. The corner
entry of log M is (−1)^(k−1)4^k/k and
has valuation 2k−s. This realizes the
logarithmic loss at n=2k in a single
near-identity matrix power. It is an
obstruction to treating the quartic tests
as arbitrary scalar interpolation data.
The full equivariance calculation avoids
that loss by using an intertwining identity
on all inputs.


### Abelian outer actions give a uniform mixed exponent of eight

Suppose the outer action images commute on each
of V,W,C. They may arise from an abelian outer group
or from an action factoring through its abelianization.
Assume the quartic norm is full on the outer group,
the coefficient modules have split gradings and full
additive norms, and each outer displacement is
divisible by four in its endomorphism ring. The mixed
pairing images of projected displacement spans then
have exponent at most eight, without freeness or a
common order assumption on the modules.

There is a small torsion distinction in using the
logarithm of a product here. Write T=1+4D and
U=1+4E. If T and U commute then 16[D,E]=0, but
D and E need not commute. Expand the intrinsic
logarithm of TU using the divided displacement
D+E+4DE. Its difference from log T+log U has
quadratic part 8[D,E]. Every word of total degree
j≥3 in D,E has coefficient divisible by sixteen:
it comes from degree j in 4D,4E with denominator
an integer at most j. Those words can be freely
reordered because 16[D,E]=0. Their coefficients
then cancel by the commutative formal logarithm
identity. It follows that

    2 log(TU) = 2 log T + 2 log U.

For each outer element, apply this identity to
the four coefficient conjugates of its action.
Their product is the identity by the full quartic
hypothesis. The sum of their logarithms is four
times the grade-zero component of the original
logarithm. Thus eight kills the grade-zero action
of every such logarithm.

The undivided logarithms of two commuting action
matrices commute exactly. In the expansion of
their commutator, the product of the coefficients
of each term contains sixteen, while
16[D^j,E^k]=0 follows by telescoping. This applies
also when one action is replaced by any coefficient
conjugate. Project the four commutator identities
onto total grade zero and sum with the inverse
phase for a fixed degree h of the first logarithm.
This isolates four times its commutator with the
degree −h component of the second logarithm.
Hence four kills every needed opposite-grade
commutator.

For the pairing, the homogeneous derivation laws
are exact by logarithmic equivariance. The graded
mixed-channel calculation only uses the degree-zero
actions, degree-zero inputs and outputs, and the
opposite-grade commutator. All are killed by eight,
so the same calculation kills the mixed pairings
of projected logarithmic displacement spans by
eight. Finally log T = (T−1)E_T where

    E_T = Σ_(j≥1) (−1)^(j−1) (4^(j−1)/j) D^(j−1).

The j=1 term is the identity and all later terms
are divisible by two. Thus E_T is invertible on a
finite 2-primary module, and the actual displacement
has the same image as its logarithm. This proves
the uniform bound for the actual outer actions.

### Central outer commutators give a uniform mixed exponent of 256

The same split grading and endomorphism divisibility
hypotheses give a rank-free bound when each outer action
image has class at most two. The quartic norm is still
assumed full on the outer group. In this case the
mixed pairing images have exponent at most 256.

Let R,S be action matrices on one module, let
Z=RSR⁻¹S⁻¹, and put A=log R, B=log S, C=log Z.
For conjugation Q=Ad R on the endomorphism ring,
Q is congruent to the identity modulo four in
its endomorphism ring. Its logarithm is ad A:
factor Q into left multiplication by R and right
multiplication by R⁻¹, whose divided differences
commute exactly. As RSR⁻¹=ZS and Z is central,
the commuting product identity gives
2(Q−1)B=2C. Also (Q−1)C=0. Hence
(Q−1)²(2B)=0. In the logarithm of Q acting on
2B, terms of index j≥3 have coefficients
4^j/j divisible by sixteen and vanish. The
j=2 term may require doubling, so

    4[A,B] = 4 log Z.

In particular 4[A,B] commutes with every action
logarithm, because C does and logarithms of
commuting actions commute exactly.

For products use the class-two logarithm formula
after multiplying by sixteen:

    16 log(RS) = 16(A+B)+8[A,B].

Here is a justification of the denominators in
this identity. Write A=4D and B=4E. The degree-j
coefficients of log(exp(4D) exp(4E)) have
valuation at least j+1. In a term of the
logarithm of order k, at least k exponential
factors supply positive degree. The factorial
denominators have valuation at most j−k and
the denominator k costs at most k−1. For
j≥3, multiplying by sixteen thus makes each
coefficient divisible by 256. The centrality of
4[A,B] says that 256[D,E] commutes with D and E.
Consequently words with those coefficients can
be collected using a central symbol for [D,E].
The collection uses the integral reordering
rule ED=DE−[D,E]. Over the rationals the
class-two exponential identity makes every
collected term of degree at least three vanish,
and the collected monomials in D,E and their
central commutator are independent in the
universal class-two enveloping algebra. Thus
the same cancellations hold with the integral
coefficients divisible by 256. The linear and
quadratic terms give the displayed identity.

This formula iterates over any list of actions
with correction eight times the sum of their
pairwise logarithmic commutators. Indeed
the group commutator of a product with a new
factor is the product of the corresponding
central commutators. The identity
4[A,B]=4 log Z and additivity of twice the
logarithm on commuting actions therefore give
additivity of eight times the cross term.

Now take the four coefficient conjugates R_i
of an outer action. Both their ordered product
and the ordered product of their squares are
the identity, by applying the quartic equation
to the element and to its square. Class-two
collection in the square of the ordered
product shows that the product of their
pairwise central commutators is the identity.
Twice the sum of the logarithms of those
commutators is therefore zero. By the
commutator identity the eightfold sum of
the logarithmic cross terms vanishes.
The product formula now gives 16 Σ_i log R_i=0,
so 64 kills the grade-zero component of
each individual logarithm.

For any pair A,B, project 4[A,B]=4 log Z
to total grade zero and multiply up to the
factor 64. This kills the total grade-zero
component of their commutator. Apply the
same identity to the coefficient conjugates
of A and use the inverse-phase extraction
to kill each opposite-grade commutator by
256. The homogeneous derivation laws hold
exactly and the grade-zero module elements
are killed by four. Thus the mixed-pairing
calculation applies with annihilator 256.
The actual displacement and its logarithm
have the same image, giving the group-action
claim.

### The class-two bound improves to 32

The action-log commutator identity above loses one
power of two, and that loss is sharp. Retain the
notations Q=Ad R, Z=RSR⁻¹S⁻¹, B=log S and
C=log Z. Choose divided endomorphisms D_Z,D_S
with Z=1+4D_Z and S=1+4D_S. The exact commuting
product calculation gives

    (Q−1)B = C + δ,    δ=8[D_Z,D_S].

Since Z is central, QD_Z agrees with D_Z up
to an endomorphism killed by four. Since
QS=ZS, QD_S agrees with D_Z+D_S+4D_ZD_S
up to the same ambiguity. Such ambiguities
vanish in the expression for Qδ. Thus

    Qδ−δ = 32 D_Z [D_Z,D_S] = 0,

where the last equality uses commutativity of
Z and S, which kills [D_Z,D_S] by sixteen.
This proves (Q−1)²B=0 without doubling B.
In the logarithm of Q acting on B, doubling
therefore suffices to discard all terms beyond
the first. We now have

    2[log R,log S] = 2 log Z.

No smaller scalar works in general. Modulo 64
take R=1+4E₁₂ and S=1+4(E₂₃+E₃₄) in upper
unitriangular matrices of size four. Their
generated group has class at most two because
all triple commutators are divisible by 4³.
The exact commutator-logarithm defect is
32E₁₄. The doubled identity and the product
identity below were also checked on 600
class-two congruence pairs.

The improved commutator identity makes
128[D,E] central for A=4D and B=4E.
Multiplying the class-two logarithm series
by eight already makes its degree ≥3
coefficients divisible by 128, by the
valuation estimate above. Thus

    8 log(RS) = 8(A+B)+4[A,B].

For a list of actions the cross term collects
using the improved commutator identity and
additivity of twice the central logarithm.
In the full quartic product, as above, the
product of the pairwise central commutators
is the identity. Twice the sum of their
logarithms is zero, so the fourfold sum of
the logarithmic cross terms vanishes. We
obtain 8Σ_i log R_i=0. Thus the grade-zero
part of each action logarithm is killed by
32. For the commutator Z of any two actions,
all four coefficient conjugates are central
and therefore commute. The abelian norm
calculation directly kills the grade-zero
part of log Z by eight. Projecting
2[A,B]=2 log Z to total grade zero thus
kills the grade-zero part of [A,B] by eight.
The inverse-phase extraction costs another
factor of four and gives 32 on each needed
opposite-grade commutator. Both ingredients
of the mixed-pairing proof now have the
same bound, so the mixed pairing exponent
is at most 32 in the class-two split models.

### Outer actions of class three give a uniform bound of 1024

Keep the split grading, full quartic and endomorphism
divisibility assumptions. Suppose each outer action
image has nilpotency class at most three. Then the
mixed-pairing exponent is at most 1024, uniformly
in module ranks and additive orders.

For actions R,S let Z=[R,S] and W=[R,Z], using the
group commutator xyx⁻¹y⁻¹. Put A=log R, B=log S,
C=log Z, D=log W and Q=Ad R. The element W is
central and collection gives

    R^m S R^(−m) = W^binom(m,2) Z^m S.

The subgroup generated by W,Z,S has class at most
two. Apply the class-two scaled product formula
and log(X^m)=m log X to get

    8 Q^m B = 8B + 8m C + 8 binom(m,2) D + 4m[C,B].

In particular (Q−1)^3(8B)=0. In the logarithm
series for Q, if Q−1=4F, then 512F^3 B=0.
For j≥3 the coefficient 16·4^j/j is divisible
by 512, so the series for 16(log Q)B truncates
after its quadratic term. Evaluate the first
and second differences of the formula above.
This gives the exact identity

    16[A,B] = 16C + 8[C,B] − 8D.

The two-variable class-two commutator identity
applies to Z and any outer action, since their
group commutator is central. Thus 2[C,B]
equals twice the logarithm of a central
action, and 2[C,F] is central among the action
logarithms for any other logarithm F. It follows
from the displayed identity that 16 times every
Lie commutator of length four in the action
logarithms vanishes, first for left-nested
commutators and then by Jacobi for all bracketings.
These two identities were tested on 600
class-three congruence samples. The scaled product
also had zero fourth differences in 160 exact
class-three samples.

For the quartic test choose logarithms A_i=4D_i
of the four coefficient conjugates. All Lie
commutators of length four in the D_i are killed
by 16·4⁴=4096. Take the series

    128 log(exp(tA_0) exp(tA_1) exp(tA_2) exp(tA_3)).

The homogeneous degree-j coefficients before
multiplication by 128 have valuation at least
j+1 by the same factorial and logarithm
denominator count as for the two-factor product.
Thus for j≥4 the scaled coefficients are divisible
by 4096. The corresponding terms vanish under
evaluation in the endomorphism ring. Indeed,
the homogeneous terms of a logarithm of a
product of exponentials are Lie polynomials
over the rationals. For j≥4 they vanish in
the universal Lie ring truncated at class
three, after rationalization. The enveloping
algebra of that free nilpotent Lie ring is
torsion-free by the integral Hall and PBW
bases, so the high-degree terms divided by
4096 belong integrally over ℤ₂ to the
associative ideal generated by the length-four
Lie relations. Each scaled generator of that
ideal vanishes on the D_i. The remaining
series is therefore a polynomial of degree at
most three in t. [Hall and PBW bases](https://academic.oup.com/book/53911/chapter-abstract/422193033)

The polynomial vanishes for nonnegative integers
t by the full quartic norm on powers. The Newton
derivative identity for degree at most three
loses at most a factor of two. Its derivative
is 128Σ_i A_i. Hence 256Σ_i A_i=0, which kills
the grade-zero logarithm by 1024.

Finally the conjugates of elements of the second
lower central subgroup commute, since the
outer image has class at most three. The abelian
quartic calculation kills the grade-zero parts
of their logarithms by eight. The identity
for 16[A,B], using the central logarithm
for 2[C,B], therefore kills the total grade-zero
part of [A,B] by sixteen. Fourier extraction
gives 64 on each opposite-grade bracket.
Together with the grade-zero logarithm bound,
the graded mixed-pairing proof gives 1024.
No bound on the nilpotence index of any
individual displacement matrix is needed.

### A uniform bound for every fixed nilpotency class of the outer action

The split graded displacement bound extends to any
fixed class c of the outer action images. It also
applies to mixed-order modules as long as their
outer displacements are divisible by four in their
endomorphism rings. The key is to bootstrap the
interpolation loss by truncating word logarithms
in the integral free nilpotent Lie ring.

Put d=c+1≥2. Work in one action endomorphism
ring of additive exponent dividing 2ⁿ. For any
action R write A=log R and choose D with A=4D.
For a word in integer powers of actions, use
exp(±t_i A_i) as its formal factors. The degree-j
coefficients of the word logarithm, expressed
in the D_i, have depth at least j+1 as before.
Taking finite powers or logarithms can be done
intrinsically in the endomorphism ring using the
divided operators. In particular all these
formal series give the actual evaluations on
nonnegative integers.

To start, truncate at degree n−2 for n≥3.
The log of a left-nested group commutator of
length d vanishes at all integer tuples by the
class assumption. Its coefficient of t_1⋯t_d
is the corresponding length-d Lie commutator
of the action logarithms. This follows by
induction on the group commutator, since the
lowest mixed term of a commutator is the
bracket of the leading terms in its inputs.
The Newton formula in d variables therefore
gives an initial exponent depth
q=d⌊log₂(n−2)⌋ annihilating the length-d Lie
commutators. For n≤2 the action is trivial.

Suppose such an annihilator 2^q is known.
Every length-d Lie commutator of the D_i is
then killed by 2^(q+2d). For degree j>c, a
homogeneous piece of a word logarithm lies
rationally in the associative ideal generated
by the length-d Lie relations. After factoring
out its coefficient depth, the same ideal
membership holds integrally by the Hall and
PBW saturation argument above. Thus every
piece with j≥q+2d−1 vanishes upon evaluation:
its coefficients contain the whole annihilator
of the length-d relations. All word logarithms
can now be truncated at degree

    m=q+2d−2.

Repeat the commutator interpolation at this
degree. It replaces the known annihilator
depth by d⌊log₂(q+2d−2)⌋. This replacement
is strictly smaller whenever
q>B_d=4d⌈log₂(4d)⌉. To see this, write x=q/d
and l=⌈log₂(4d)⌉. At x=4l one has
log₂(d(x+2))≤l−2+2l<4l, and
x−log₂(d(x+2)) is increasing thereafter.
Repeated replacement hence yields an
annihilator depth at most B_d, independent
of both n and the rank. It can be tightened
further by applying the same replacement to
B_d whenever it decreases.

Finally, truncate every word logarithm at
m=B_d+2d−2 and put L=⌊log₂ m⌋. The quartic
word of the powers of one action has zero
logarithm on all integers. Its derivative
is four times the grade-zero operator, which
is thus killed by 2^(L+2). The quartic word
of the commutator of two actions in powers
has mixed derivative four times the total
grade-zero component of their logarithmic
commutator. It is killed after another
2L powers of two by the two-variable Newton
estimate. Inverse-phase extraction using the
coefficient conjugates of the first action
adds a factor of four and gives 2^(2L+4)
on each opposite-grade commutator. Exact
logarithmic pairing equivariance and the
graded calculation now give the same bound
on the mixed pairing images of actual
displacements.

In particular the bounds in this family no
longer need fixed rank, fixed additive order,
or bounded nilpotence of individual operators.
The estimate grows with the nilpotency class
of the outer action image. The unrestricted
class case still requires another argument.

### The fixed-class bound is local and can ignore bounded-order action tails

The fixed-class estimate only needs a class bound
on the subgroup generated by the coefficient orbits
of the two outer elements used in a pairing. This
uses at most eight generators. The grade-zero norm
test for one of their logarithms uses only its own
orbit. The opposite-grade commutator test uses
their two orbits, and exact logarithmic equivariance
does not require any additional group elements.
After applying the mixed calculation to each pair
of generating displacements, take additive spans.
A bound for these orbit subgroups is therefore
enough even if the global outer action group has
unbounded class.

A bounded exponent tail can be removed before
applying that local test. Fix e≥0 and suppose the
(c+1)-st lower-central subgroup of each of these
orbit subgroups acts on all three modules by
operators of order dividing 2^e. For a congruence
operator T=1+4D, one has

    T^(2^e)=1   ⇔   2^e (T−1)V=0.

For the forward implication take a logarithm:
log(T^(2^e))=2^e log T exactly, since divided
displacements of powers of T are polynomials
in D and commute. The images of log T and T−1
are equal. In the reverse direction the same
image equality gives 2^e log T=0, and the
intrinsic one-variable exponential recovers
T^(2^e)=1.

Now quotient each module V,W,C by its
2^e-torsion submodule. The graded pairing
descends because any pairing with a 2^e-torsion
input has 2^e-torsion output. The coefficient
gradings and outer quartic and divisibility
conditions are inherited. Each relevant
orbit subgroup then acts with class at most c
on the quotient modules. The fixed-class
calculation kills their mixed pairing images
there by its previous bound M_c. Lifting
back costs only 2^e, so the original mixed
pairing exponent is at most 2^e M_c.

Thus the remaining unrestricted problem can
be approached by bounding the order of the
high commutator actions in these small
coefficient-stable orbit subgroups, without
requiring an overall bound on their class.

### The quartic norm does not bound the order of local lower-central tails

The bounded-order orbit-tail condition cannot be
deduced from the splitting identity and the
congruence hypotheses alone. This already fails
on split free modules of rank three with a
nonzero equivariant pairing.

Let R=ℤ₂[i]/2ⁿ and A=R². Write F for the operator
interchanging its two coordinates and set

    D=(1+2F)(1−2F)⁻¹,    T=diag(i,−i).

Both denominators are invertible, and

    D−1=4F(1−2F)⁻¹,    TDT⁻¹=D⁻¹.

Let K=A⋊⟨t⟩ with t acting by D and having the
order of D. This is a finite powerful 2-group:
D is congruent to the identity modulo four,
and all group commutators lie in 4A⊆K⁴.
The coefficient α acts by T on A and inverts
t. It has order four. In K⋊⟨x⟩, with x inducing
α and x⁴=1, the square of every element of
xK lies in Ax², since x inverts the quotient
by A. Since x² inverts A, all these squares
have order at most two. Hence the quartic
norm is full on K.

Use V=W=A⊕R with action

    ρ(a,t^j) = [[D^j, 4a], [0, 1]].

The coefficient operator diag(−T,−1)
intertwines this action with α. Its grades
are 3, 1 and 2, all nonzero, so its additive
quartic norm is full. Every action is
congruent to the identity modulo four
in the endomorphism ring. For a nonzero
pairing take C=Λ²V/Λ²A and let the pairing
be wedge followed by projection. The
submodule Λ²A is invariant under the outer
action and coefficient. The quotient has
grades 1 and 3, so its additive norm is
full as well, and its actions are again
congruent to the identity modulo four.

Take the two outer elements t and a primitive
coordinate vector a∈A. For any fixed c≥1 the
commutator obtained by applying t to a
successively c times lies in the (c+1)-st
lower-central subgroup of their coefficient
orbit subgroup. Its translation vector is

    (D−1)^c a = 4^c (F(1−2F)⁻¹)^c a.

The operator in parentheses is invertible.
In ρ this translation acts by the upper-right
entry 4(D−1)^c a, so its operator order is
2^(n−2c−2) for n>2c+2. This goes to infinity
at every fixed depth c. The affine
representation has no displacement in its
grade-two quotient, so the example does not
make the mixed pairing large. It shows
that bounded-order lower-central tails
are too strong as a general route even in
the split setting. The separate fixed-rank
mixed-pairing bound still applies here.

### A stable abelian commutator module gives a mixed exponent bound of 64

There is a different sufficient condition that allows
the tail orders to grow. Suppose the outer group has
a coefficient-stable abelian normal subgroup N with
abelian quotient. Keep the split grading, full norms
and divisibility of action differences in the
endomorphism rings. On each module let L_N be the
additive ℤ₂[i]-span of the action logarithms of N.
Assume that for each outer action R one can choose
D_R with log R=4D_R and [D_R,L_N]⊆L_N.
Then the mixed-pairing exponent is at most 64.

First, if Z∈N and S is any action, the difference
log(ZS)−log S belongs to L_N. Its linear term is
log Z. Every higher homogeneous term is a Lie
polynomial in the divided logarithms D_Z,D_S.
As an associative polynomial of degree j its
coefficient depth is at least j+1. The
Dynkin–Specht–Wever operator rewrites it in
left-nested brackets at cost v₂(j), leaving
coefficients divisible by four. Any nonzero
left-nested term begins with distinct inputs
D_Z and D_S. Its first bracket multiplied by
four lies in L_N because 4D_Z=log Z. Further
brackets preserve L_N by hypothesis. This
proves the assertion by summation.
[Dynkin–Specht–Wever identity](https://reutenauer.math.uqam.ca/wp-content/uploads/2024/04/Reutenauer1986_Chapter_TheoremOfPoincare-Birkhoff-Wit.pdf#page=17)

For arbitrary R,S put Z=RSR⁻¹S⁻¹, Q=Ad R
and B=log S. The assertion gives
(Q−1)B=log(ZS)−log S∈L_N. Also Q has a
divided displacement preserving L_N, by
writing Q=exp(ad log R) and factoring four
out of this series using ad D_R. Hence
log Q applied to B belongs to L_N: the
j-th term is the divided displacement
iterated j−1 times on (Q−1)B, with
integral coefficient (−1)^(j−1)4^(j−1)/j.
As log Q=ad log R this puts [log R,log S]
in L_N exactly.

In a product of any list of outer actions,
every homogeneous logarithm term of degree
j≥2 can now be put in L_N after multiplication
by two. For this use the same coefficient
estimate j+1−v₂(j) after Dynkin bracketing.
Every left-nested bracket on the D_R has
its first bracket in L_N after multiplying
by sixteen, by the result just proved.
The remaining adjoints preserve L_N.
For j≥3 the coefficient depth is at least
three, so the extra factor of two suffices.
For j=2 the term is one half of a sum of
[log R,log S], and doubling suffices there
as well. Apply this to the full quartic
product. Its logarithm is zero, so twice
the sum of the four action logarithms
belongs to L_N.

The coefficient conjugates of elements of
N commute. The abelian norm argument kills
the grade-zero projection of L_N by eight.
Twice the sum in the quartic test is eight
times the grade-zero operator, so that
operator is killed by 64. The commutator
of two arbitrary action logarithms is in
L_N, hence its grade-zero projection is
killed by eight. The Fourier extraction
gives 32 on the opposite-grade pieces.
The graded pairing argument then gives
the stated bound of 64.

In the affine example above N=K′ acts
as translations with entries in 16A on
V and W. Their logarithms are exactly
their translation matrices, so L_N is
the full module of those entries. The
divided logarithms can be chosen block
upper triangular with bottom diagonal
zero, and their adjoints preserve this
translation module. On C the translations
act trivially. Thus the extra stability
hypothesis is compatible with unbounded
orders at every fixed lower-central depth.
Whether it follows from a useful intrinsic
condition on general powerful actions is open.

### A stable enlargement can replace the commutator logarithm span

The stable-module proof does not require the
stable module to be exactly L_N, or N itself
to be abelian. It suffices that N is normal
with abelian quotient and that the logarithms
of N lie in a coefficient-invariant additive
submodule M on each of V,W,C with both
properties below.

- For each outer action one can choose its
  divided logarithm D_R so that [D_R,M]⊆M.
- The grade-zero projection of M is killed
  by a common positive integer E.

The proof that log(ZS)−log S and [log R,log S]
belong to the stable submodule uses only that
log Z is in it. The Dynkin bracketing argument
for the full quartic word likewise puts
8 times the grade-zero operator in M.
The opposite-grade commutator test costs
four times E, and the grade-zero operator
test costs eight times E. Thus the mixed
pairing exponent divides 8E. This replaces
the abelian norm calculation on L_N by a
condition on any suitable larger module.

For an example where the enlargement is
needed for a particular choice of N, use
the full affine powerful group above with
two-dimensional A. Take as N the subgroup
of translations on the submodule
L=R e₁+4R e₂. It is coefficient-stable and
normal, and contains K′=4A, hence has abelian
quotient. The affine log image of N on V
is precisely the translation matrices with
columns in 4L. The divided logarithm of t
has linear block uF with u an odd scalar:
the expansion of log((1+2F)(1−2F)⁻¹)/4
has first term F and every later term a
multiple of 4F because F²=1. Its adjoint
takes the translation with column 4e₁ to
the translation with column 4u e₂, which
does not belong to 4L for n≥4. Changing
the divided logarithm by an endomorphism
killed by four does not affect its adjoint
on a translation divisible by four. Thus
L_N itself fails the stability condition
for every choice of division in this
example. The same check applies on W.

In contrast, the module M of all translation
matrices is stable under the divided
logarithms and has no grade-zero component,
so the enlarged criterion applies with E=1.
On C the translations act trivially.
For this example the smaller choice N=K′
also works, as established above. The
instability is a genuine issue for a
specified normal subgroup, and it does
not force a large mixed pairing.

### A graded filtration transfers bounds from the diagonal actions

The nilpotency class of the whole outer action is
irrelevant when its large coefficient grades can
be located on separate layers. On each of V,W,C
take an invariant graded filtration. Assume that
each action admits an endomorphism division of
its displacement by four that preserves the
filtration. This is automatic for a split graded
block decomposition with block upper-triangular
actions: discard the lower blocks of any divided
displacement, since four kills those blocks
already. The condition also makes logarithms,
their homogeneous components and their brackets
preserve the filtration and descend to the
associated graded.

Suppose the associated graded actions each have
class at most c on every layer. For each grade a
of a module U, suppose there is a layer
F_j/F_(j−1) such that both
F_(j−1)∩U_a and U_a/(F_j∩U_a) are killed by an
integer E. This places all but the bounded-order
part of grade a in a chosen layer. No bound on
the number of layers is needed. Put B_c equal to
the bound from the fixed-class calculation.
The mixed-pairing exponent for the original
modules is at most E² B_c.

Indeed the quartic and commutator tests used in
the fixed-class calculation are operator
identities on each filtered factor, independently
of the pairing. Thus B_c times the grade-zero
part of any action logarithm, and B_c times any
opposite-grade logarithmic bracket, act as zero
on every filtered factor. These multiplied
operators preserve grade and lower the
filtration. If Z is any such operator and
u∈U_a, then Eu is in F_j by the upper torsion
condition. Consequently EZu=Z(Eu) lies in
F_(j−1)∩U_a and is killed by E. This bounds
the actual operators on U by E²B_c.
Apply the exact derivation identities and
the mixed-channel calculation as before.

If each grade is supported on just one layer,
take E=1. In particular with commuting
diagonal action images the sharper abelian
operator test gives mixed exponent at most
eight, even when the off-diagonal action has
unbounded order or nilpotency class. The
affine construction above is an example: its
primitive grades lie in the translation
submodule and its grade two lies in the
one-dimensional quotient, while the
diagonal actions commute. The filtration
argument needs no assumption on the class
or order of the off-diagonal action.

### Inner squared actions have a full-fibre threshold of seven eighths

For a finite powerful 2-group P with a shifted
quartic coefficient inducing θ, assume θ² is inner.
The class bound at density above 3/4 improves
from four to three, so a fibre above 7/8 is
already full. This does not require the element
implementing θ² to have bounded order.

Write θ²=Ad(y). Since θ⁴=1, y² is central.
For a squared displacement z=x⁻¹θ²(x),
the commutator-order theorem in P/Z(P) gives
z²∈Z(P), because the image of y has order at
most two. Also yzy⁻¹=z⁻¹, by the formula for
z and centrality of y². It follows that
z²=z⁻² and z⁴=1. Each such displacement
belongs to P′⊆P⁴. Their normal closure D
therefore lies in Ω₂(P²), since all their
conjugates still have order at most four.
Crucially Ω₂(P²) has exponent at most four.
[Fernández-Alcober, Theorem 1(i) and (iv)](https://arxiv.org/pdf/1108.0521)

In P/D the induced coefficient is involutory,
and the projected fibre still has density
above 3/4. The involutory inversion argument
gives exponent at most four for (P/D)′.
Since D has exponent at most four, P′ has
exponent at most sixteen. Powerful embedding
of the lower central terms gives exponent at
most four for γ₃(P), and γ₄(P)=1. The
class-three fibre gap gives the full identity
at density above 7/8.

The same improvement works when θ² acts
trivially on the abelianization and its
squared displacements are killed by 2^k
for k≥1. Then D≤Ω_k(P²), and the bound on
P′ is 2^(k+2), one binary power below the
bound for unrestricted squared displacements.
If θ² is inner on P/Z_l(P), the first argument
applied in that quotient gives class at most
l+3 in P and the full-fibre threshold
1−2^(−(l+3)).

### The inner-square case gives a global coset power at density above three quarters

Keep the inner-square hypotheses, but require only
a fourth-power fibre of density greater than 3/4.
Choose its passing centre j, so j⁴=1 and
θ=Ad(j)|_P. The displacement subgroup D above
has exponent at most four, and the quotient
Q=P/D has an involutory coefficient action.
As in the inversion argument, xθ(x) belongs
to Ω₁(Q) for every x∈Q, and Ω₁(Q) has
exponent at most four. The image of (xj)^4
in Q is (xθ(x))², of order at most two.
Thus (xj)^8 belongs to D for every x∈P,
and consequently

    (xj)^32=1   for every x∈P.

This is a full positive equation even at
densities for which fullness of the original
fourth-power fibre remains unproved. More
generally the same reasoning gives exponent
2^(k+3) on the coset when θ² acts trivially
on the abelianization and its squared
displacements are killed by 2^k.

There is also a stronger structural conclusion
for the inner-square case. The displacement
subgroup is generated by the displacements
themselves, since for δ(x)=x⁻¹θ²(x) one has
δ(xu)=δ(x)^u δ(u), with a^u=u⁻¹au.
By the class-three bound D lies in the
abelian subgroup P′. Conjugation by y
inverts each generator of D and hence
every element of D. The class-two bound
for Q gives γ₃(P)≤D. Since γ₃(P) is
central, inversion by y on this subgroup
must be the identity. Thus γ₃(P) is
elementary abelian, and (P′)² is central
because [P′,P] is central of exponent
dividing two.

### The global inner-square coset power can be lowered to sixteen

At the same density above 3/4, the coset Pj in fact
has exponent dividing sixteen. Use the class-three
conclusions above, in particular that D is abelian,
θ² inverts D and [D,P] lies in the central elementary
abelian subgroup γ₃(P).

For s=xj let φ=Ad(s) on D and write β_p for inner
conjugation by p∈P there. Then

    φ² = −β_(xθ(x))

in additive notation on D. Every β_p is an
involution on D because its displacement has
central image of exponent at most two. Hence
φ⁴=1 and 1+φ² has image in [D,P]. It follows
that the sum of the eight powers of φ is

    1+φ+⋯+φ⁷ = 2(1+φ)(1+φ²) = 0 on D.

Since θ commutes with Ad(y)=θ², write θ(y)=yc
with c∈Z(P). Moreover θ²(y)=y, so θ(c)=c⁻¹.
The displacement sys⁻¹y⁻¹ is a product of an
element of D and c. In the corresponding
displacement under s⁸ the D factors give the
eight-term sum above, and the central factors
cancel in inverse pairs, because conjugation
by s on Z(P) is θ. Therefore s⁸ commutes with y.
The previous bound already placed s⁸ in D,
where conjugation by y is inversion. We obtain
(s⁸)²=1 and thus the global identity (xj)^16=1
throughout the coset.

### The eighth-power obstruction lies in the central squared displacement

In the inner-square case at density above 3/4,
the quotient Q=P/D has class at most two and
its projected fourth-power fibre is already
full by the class-two gap. Thus (xj)^4 belongs
to D for every x∈P. As D has exponent at most
four, this also gives a shorter proof of the
global sixteenth-power identity.

Put p=xθ(x), so s²=pj² for s=xj. The same
quotient result gives p²∈D. Write p^y here
for y p y⁻¹, so s⁴=p p^y. Since p^y differs
from p by an element of D⊆P′, the commutator
of p and p^y lies in the central group
[D,P]. Also (p^y)²=(p²)⁻¹, because y inverts
D. Consequently the eighth-power defect is
exactly

    s⁸ = [p^y,p]

with commutator xyx⁻¹y⁻¹. In particular it lies
in [D,P] rather than merely in D.

The four-term conjugation norm on D in the
previous argument is (1+φ)(1+φ²). The image
of 1+φ² is in [D,P], where φ is just θ because
this group is central in P. The central factor
c from θ(y)=yc still cancels after four terms.
It follows that the defect also lies in
(1+θ)[D,P]. Hence if the coefficient fixes
[D,P] pointwise, that image is zero because
[D,P] has exponent at most two. Under this
additional condition, the full coset already
satisfies (xj)^8=1 at density above 3/4.

### The powerful basis removes the eighth-power obstruction

Under the inner-square hypotheses alone, density
above 3/4 in fact forces (xj)^8=1 throughout the
coset. No extra fixed-point condition on [D,P]
is needed.

The key basis consequence for a finite powerful
2-group P is

    u² ∈ P⁴  ⇒  u ∈ Ω₁(P) P².

Choose a powerful basis a_i, so P is the ordered
product of the cyclic subgroups ⟨a_i⟩ with unique
coordinates. The fourth powers a_i⁴ generate P⁴
and form an ordered cyclic product there. Uniqueness
in P makes the size of that product exactly the
product of the orders of the a_i⁴. Since P/P⁴
is abelian, its cyclic coordinate factors therefore
have orders exactly min(4,order(a_i)). An element
whose square is trivial in this quotient has even
coordinates on the factors of order four. Its
remaining coordinates come from basis elements of
order two in P. This proves the claimed inclusion.
[Analytic Pro-p Groups, Theorem 2.7, Corollary 2.8 and Exercise 2.9](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/ddsms.pdf#page=56)

In the inner-square argument put p=xθ(x).
The full projected quartic on P/D gives p²∈D,
and D⊆P⁴. Thus p is a product of involutions
and squares. The group P has class at most three
and γ₃(P) has exponent at most two, as established
above. Triple commutators are central and
trilinear on the abelianization. Therefore
a square in either outside slot of [p,y,p]
contributes trivially.

For involutions a,b, the element [a,y] has
order at most two by the powerful commutator
order bound. It also belongs to P′⊆P², so it
is v² for some v of order at most four.
Fernández-Alcober's bound for commutators of
powers, with i=1 and j=1, makes [v²,b]=1.
Thus [a,y,b]=1 for every pair of involutions.
Trilinearity then gives [p,y,p]=1.
[Fernández-Alcober, Theorem 1(i) and (ii)](https://arxiv.org/pdf/1108.0521)

The exact eighth-power defect found above
was [p^y,p], with p^y=y p y⁻¹. It is the
corresponding triple commutator up to inversion,
so it vanishes. This gives a global positive
eighth-power equation on the coset at density
above 3/4. The fourth-power fibre itself is
still only known to be full above 7/8.

### The coset power law lifts through any finite central series

Let Pj be a shifted quartic coset with j⁴=1
and write w(x)=(xj)^4. Suppose the identity
fibre of w has density greater than one half.
For any θ-invariant central series
1=Z₀≤Z₁≤⋯≤Z_l of normal subgroups of P, with
Z_i/Z_(i−1) central in P/Z_(i−1), one has

    w(Z_i) ⊆ Z_(i−1).

Indeed fix z∈Z_i and intersect the passing
set with its right translate by z⁻¹ to find
x with both w(x)=1 and w(xz)=1. In the
quotient by Z_(i−1), the four conjugates
of z are central. Collecting these factors
in the quartic product gives
w(xz)=w(x)w(z) there, so w(z) is trivial
in the quotient.

Now assume the coset in P/Z_l has exponent
dividing m, where m is a multiple of four.
For s=xj start from s^m∈Z_l. Whenever
s^a∈Z_i, conjugation by x is trivial on its
image in Z_i/Z_(i−1). Conjugation by s
fixes its own power, hence θ=Ad(j)|_P fixes
that image too. The image of w(s^a) is
therefore the fourth power s^(4a) in the
layer. By the contraction above,
s^(4a)∈Z_(i−1). Descending the series
proves the full coset law s^(m·4^l)=1.

In particular, for powerful P and density
above 3/4, if θ² is inner on P/Z_l(P), the
inner-square eighth-power result applies
there. The whole original coset then
satisfies (xj)^(8·4^l)=1. This bound is
independent of the orders of the central
layers and uses the same density threshold
for every fixed central depth.

### A positive equation lifts through a solvable normal subgroup

Let $P$ be finite, let $j$ normalize $P$, and suppose
more than half of $Pj$ consists of elements with fourth
power one. Let $N$ be a $j$-invariant normal subgroup of
$P$ of derived length $d$. If the image of $Pj$ in
$\langle P,j\rangle/N$ satisfies $s^m=1$, then $P$
satisfies a positive equation of degree $m4^d$, where
degree counts occurrences of the variable.

To see this, take $j$-invariant normal subgroups $K\le H$
of $P$ with $H/K$ abelian. Partition $Pj$ into right
cosets of $H$. One coset has a passing fraction greater
than one half. Choose a passing representative $t$ of
that coset, so $t^4=1$. Conjugation by $t$ preserves
$H$ and $K$. Modulo $K$, the map $h\mapsto (ht)^4$
on $H$ induces the endomorphism

$$
1+\operatorname{Ad}(t)+\operatorname{Ad}(t)^2+\operatorname{Ad}(t)^3
$$

of the abelian group $H/K$, written additively. Since
the fibres of $H\to H/K$ have equal size, more than half
of $H/K$ lies in its kernel. The kernel is therefore
the whole group, so $(ht)^4\in K$ for every $h\in H$.

One passing representative works for all the layers.
Choose a coset of $N$ with a passing majority and then
refine it by right cosets of $N'$. At least one of the
smaller cosets still has a passing majority. Repeat
down the derived series to a singleton $\{t\}$.
For every $i$, the right coset $N^{(i)}t$ has a passing
majority by construction. Thus the same map
$W_t(h)=(ht)^4$ sends $N^{(i)}$ into $N^{(i+1)}$ for
every $i$.

Since $Pt=Pj$, start with $u_0(x)=(xt)^m\in N$ and
set $u_{i+1}(x)=W_t(u_i(x))$. Then $u_i(x)\in N^{(i)}$
for all $x\in P$, and $u_d(x)=1$ is the asserted equation.
Each step multiplies the degree by four, and the
expanded equation uses only the single coefficient $t$.
In particular, when the quotient has the full quartic
law, the equation is $W_t^{\circ(d+1)}(x)=1$.

In particular, for a powerful 2-group $P$, with $j^4=1$
and density above $3/4$, if the square of the action of $j$ is inner on
$P/N$, the quotient has the eighth-power law above.
The density bound survives projection because the
quotient fibres have equal size. Thus the original group
has a positive equation of degree $8\cdot4^d$, independent
of the sizes of the derived layers.

### A single abelian layer can have unbounded coset exponent

The central-series conclusion about a literal power of
every coset element requires more than the hypotheses of
the solvable lift. Let $n\ge 3$, set
$A=(\mathbb Z/2^n\mathbb Z)^2$, and let $P=A\rtimes C_4$,
with generator $c$ of $C_4$ acting on $A$ by the rotation
$R(u,v)=(-v,u)$. Adjoin an independent central element
$j$ of order four. The image of $Pj$ modulo the abelian
normal subgroup $A$ satisfies the quartic law.

For $a\in A$ and $0\le i<4$, in additive notation on $A$
we have

$$
(a c^i j)^4=(I+R^i+R^{2i}+R^{3i})a.
$$

For $i=1,2,3$ the endomorphism is zero, using $R^2=-I$.
For $i=0$ it is multiplication by four, whose kernel has
size 16. The passing fraction is therefore
$3/4+4/2^{2n}$, strictly above three quarters for every
$n$. Yet $a j$ has order $2^n$ whenever $a$ does.
Consequently no uniform coset exponent follows from the
quartic quotient law and a single abelian layer at
density above three quarters. The positive equation of
degree 16 from the solvable lift still applies. These
groups are outside the powerful 2-group setting since
the commutator with $c$ need not lie in $P^4\subseteq 4A$.

### A small action on each abelian layer recovers a coset power

Let $H/K$ be an abelian section normal in
$\langle P,j\rangle$, with $H\le P$. Let $r$ be the
order of the image of $P$ acting on $H/K$. If the
quartic passing fraction in $Pj$ is greater than
$1-1/(2r)$, every action realized by an element of
$Pj$ has zero quartic norm on $H/K$.

Indeed, partition $Pj$ by its induced action on $H/K$.
There are $r$ classes of equal size, so each has a
strict passing majority. The subgroup $H$ acts
trivially on $H/K$, and hence each action class is a
union of right cosets of $H$. Choose a majority coset
in the class and a passing representative $t$ in it.
The map $h\mapsto(ht)^4\bmod K$ on $H/K$ is the
quartic norm of the common action in the class. Its
kernel contains more than half of $H/K$, making the
norm zero.

Now let $s\in Pj$ and suppose $s^m\in H$. Its image
in $H/K$ is fixed by the action of $s$, so the zero
norm of this image is $4(s^mK)$ in additive notation.
Thus $s^{4m}\in K$. For a series of abelian sections
of length $d$, the same argument gives the literal
coset power $s^{m4^d}=1$, provided the density exceeds
$1-1/(2r_i)$ at each layer and $s^m$ starts in the
top subgroup. The central-series case corresponds to
$r_i=1$ throughout.

The strict threshold is necessary already at $r=2$.
Take $P=C_8\rtimes C_2$ with the inversion action,
$H=C_8$, $K=1$, and an independent central $j$ of
order four. All eight elements of the inversion
class pass, and four of eight in the trivial action
class pass. The density is $3/4$, while the norm in
the trivial action class is multiplication by four
on $C_8$, which is nonzero.

### The density margin bounds the exponent on an abelian layer

Keep the action-class decomposition for $H/K$ above,
and write $\delta$ for the passing fraction in $Pj$.
For an action $R$ realized on $H/K$, write $\delta_R$
for the passing fraction in that action class and
$T_R=1+R+R^2+R^3$ for its norm. On any right coset
of $H$ in the class, the set passing the quartic test
is either empty or has fraction at most
$1/|\operatorname{im} T_R|$. Indeed, if the coset
contains a passing representative $t$, translation to
$Ht$ identifies the projected passing set with the
kernel of $T_R$. The original passing set is contained
in its preimage. Thus

$$
\delta_R\le \frac{1}{|\operatorname{im} T_R|},
\qquad
\delta_R\ge 1-r(1-\delta).
$$

Suppose $H/K$ is a 2-group and
$\epsilon=1-r(1-\delta)>0$. Let $B$ be the largest
power of two at most $1/\epsilon$. Every norm image
has order at most $B$ and exponent dividing $B$.
For $s\in Pj$ with $s^m\in H$, its power $s^mK$
is fixed by the action of $s$. The norm of that power
is $4(s^mK)$, which is annihilated by $B$. Therefore
$s^{4Bm}\in K$. Iterating this through abelian
2-group sections gives a uniform coset exponent
depending only on the quotient exponent, the action
class counts and the density margin. For $r=4$
the bound applies at any fixed density above
three quarters. The rotation examples have margin
tending to zero and their orders grow without bound.

There is also a bound on the exceptional fraction
without requiring $\epsilon>0$. Suppose $s^m\in H$
for all $s\in Pj$ and fix a power of two $L\ge 8$.
If $s^mK$ has order at least $L$, its norm has order
at least $L/4$. The whole action class of $s$ then
has passing fraction at most $4/L$. The proportion
of elements with $s^mK$ of order at least $L$ is
therefore at most $(1-\delta)/(1-4/L)$.

### Congruent actions can give a coset power at majority density

Let $A=H/K$ be an abelian 2-group section normal in
$\langle P,j\rangle$. Suppose more than half of
$Pj$ passes the quartic test. Write $R_s$ for the
action on $A$ of $s\in Pj$. Either of the following
conditions suffices to descend a literal power across
this layer:

- Every action of $P$ belongs to
  $I+8\operatorname{End}(A)$.
- Every action of $P$ belongs to
  $I+4\operatorname{End}(A)$ and the square of the
  action of $j$ belongs to $I+2\operatorname{End}(A)$.

Choose a majority right coset of $H$ and a passing
representative $t$ in it. The majority argument gives
$I+R_t+R_t^2+R_t^3=0$ on $A$. For any $s\in Pj$
with $s^m\in H$, write $h=s^mK$ additively. Then
$R_s h=h$. In the first case $R_t-R_s=8D$ for some
endomorphism $D$, since $ts^{-1}\in P$. Directly
expanding the norm on $h$ gives

$$
0=4h+8(3I+2R_t+R_t^2)Dh.
$$

In the second case $R_t-R_s=4D$, and
$3I+2R_t+R_t^2$ belongs to $2\operatorname{End}(A)$
because $R_t$ agrees with the action of $j$ modulo
$2\operatorname{End}(A)$. Hence the expansion again
gives $4h=8Eh$ for an endomorphism $E$.
The map $I-2E$ is invertible, since $2E$ is nilpotent
on the finite abelian 2-group $A$. Cancelling it in
$4(I-2E)h=0$ yields $4h=0$ and $s^{4m}\in K$.

For a normal series of $d$ abelian 2-group layers
obeying these conditions, a coset power $s^m$ in the
top subgroup therefore gives $s^{m4^d}=1$ throughout
the original coset. The same majority hypothesis is
used at every layer, and the bound is independent of
the number of possible induced actions.

### Commuting actions modulo eight also suffice

The condition on the square of the action of $j$ can
be replaced by commutation. Keep the abelian 2-group
section $A=H/K$ and a strict majority of passing
quartics. Suppose the action of $P$ lies in
$I+4\operatorname{End}(A)$ and any two actions from
$Pj$ commute modulo $8\operatorname{End}(A)$. This
includes the case of an abelian action image, even
when the square of the action of $j$ is nontrivial
modulo $2\operatorname{End}(A)$.

Choose the same majority representative $t$ as above,
with zero quartic norm on $A$. For $s^m\in H$, put
$h=s^mK$ and $U=R_t-R_s\in4\operatorname{End}(A)$.
The endomorphisms $U$ and $R_s$ commute modulo
$8\operatorname{End}(A)$. Binomial expansion in that
quotient ring, followed by application to $h$ with
$R_s h=h$, gives

$$
0=(I+R_t+R_t^2+R_t^3)h
  =4h+(6U+4U^2+U^3)h+8E_0h
$$

for some endomorphism $E_0$. Each of $6U$, $4U^2$
and $U^3$ is divisible by eight in the endomorphism
ring. Thus $4h=8Eh$ for some endomorphism $E$,
and invertibility of $I-2E$ again yields $s^{4m}\in K$.
It is enough that the chosen majority representative's
action commute modulo eight with all the others.
The criterion can be mixed with the preceding ones
on different layers of a single normal series.

### The power lift only needs a drop in element orders

On an abelian 2-group section $A$, write
$A[2^e]=\{a:2^ea=0\}$. Let $J_k$ consist of the
endomorphisms sending every $A[2^e]$ into
$A[2^{\max(e-k,0)}]$. These are two-sided ideals
because every endomorphism preserves all torsion layers.
They satisfy $J_aJ_b\subseteq J_{a+b}$ and
$2^k\operatorname{End}(A)\subseteq J_k$.

At strict majority density, choose a passing
representative $t$ whose action on $A$ has zero
quartic norm. For each $s\in Pj$ put $U=R_t-R_s$.
It suffices to have

$$
U\in J_2,\qquad R_t^2U-UR_s^2\in J_3.
$$

Indeed, for $s^m\in H$ write $h=s^mK$, so that
$R_s h=h$. The norm expansion on $h$ gives
$0=4h+(3I+2R_t+R_t^2)Uh$. Modulo the action of
$J_3$ on $h$, the last summand is
$3Uh+UR_s^2h=4Uh$, which is also the action of
an endomorphism in $J_3$. Thus $4h\in J_3h$.
If $h$ has order $2^e$ with $e\ge3$, the left side
has order $2^{e-2}$ and every element of $J_3h$
has order dividing $2^{e-3}$. This forces $4h=0$,
giving $s^{4m}\in K$.

The second condition follows if both squares are
the identity modulo $J_1$, or if $R_t$ and $R_s$
commute modulo $J_3$. In the latter case,
$R_t^2U-UR_s^2$ agrees modulo $J_3$ with
$U(R_t+R_s)U$, which lies in $J_4$. This formulation
allows order-lowering maps that are not divisible
by four. For example, on $C_8\oplus C_2$ the map
sending the first generator to the second and the
second to zero belongs to $J_2$ but is not four
times an endomorphism.

### A shallow action quotient suffices for the density test

The density argument for a bounded number of actions
also works when only their images modulo $J_3$ are
bounded. Let $r$ be the size of the image of $P$
acting on $A$ modulo $J_3$. If the passing fraction
exceeds $1-1/(2r)$, each of the $r$ classes of $Pj$
by its induced action modulo $J_3$ has a passing
majority. Each class is a union of right cosets of $H$
because $H$ acts trivially on $H/K$. For each $s$,
choose a majority coset in its class and a passing
representative $t$ in it. The norm of $R_t$ is zero
on $A$ and $R_t-R_s\in J_3$. For $s^m\in H$ the
quartic norm of its image under $R_s$ is just four
times that image. The two norms agree modulo $J_3$,
so the order argument above yields $s^{4m}\in K$.

In particular, suppose the action of $P$ lies in
$I+J_1$. Squaring $I+V$ gives $I+2V+V^2$, which
belongs to $I+J_2$ if $V\in J_1$. Squaring again
puts the action in $I+J_3$. Thus $P^4$ acts trivially
modulo $J_3$ and $r\le [P:P^4]$. The required
density can therefore be controlled by the index of
the fourth-power subgroup even when the full action
image grows with the exponent of $A$.

The density-margin exponent bound works with the same
quotient. For $s\in Pj$ with $s^m\in H$, write $h=s^mK$.
Suppose $h$ has order $2^e$ with $e\ge3$. Every action
$R$ in the class of $s$ has quartic norm on $h$ equal
to $4h$ plus an element of $A[2^{e-3}]$. The norm
therefore has order exactly $2^{e-2}$. In any right
coset of $H$ within that action class, either no point
passes or a passing representative identifies the
projected passing set with the norm kernel. The passing
fraction in the coset is at most $2^{-(e-2)}$, since
the norm image contains an element of order $2^{e-2}$.
The same bound holds in the whole action class of $s$.

Write $\delta$ for the original passing fraction.
All classes have passing fraction at least
$\epsilon=1-r(1-\delta)$. If $\epsilon>0$, set $B$
to the largest power of two at most $1/\epsilon$.
The preceding estimate implies $2^{e-2}\le B$, so
$s^{4Bm}\in K$ for every $s$ whose $m$-th power
lies in $H$. This also covers $e\le2$. Thus the
bounded-exponent lift requires only $\delta>1-1/r$,
using the shallow quotient size in place of the
order of the full action image. If $\epsilon>1/2$,
then $B=1$ and this recovers the factor-four descent.

### Bounded exponent spread converts image containment into an order bound

Suppose the cyclic summands of the abelian section
$A=H/K$ have orders between $2^a$ and $2^{a+w}$,
and assume strict majority quartic density. Let $I_k$
denote endomorphisms with image in $2^kA$.
Then $I_iI_j\subseteq I_{i+j}$ and, for $k\ge w$,
$I_k\subseteq J_{k-w}$. Indeed an element killed by
$2^e$ lies in $2^{\max(a-e,0)}A$. Its image under an
endomorphism from $I_k$ thus lies in
$2^{k+\max(a-e,0)}A$ and is killed by
$2^{\max(e-k+w,0)}$.

Assume the action of $P$ lies in $I+I_2$ and the
square of the action of $j$ lies in $I+I_1$. This
uses image containment, which allows maps between
unequal cyclic summands. Choose a majority
representative $t$ with zero norm as above. For
$h=s^mK$, where $s^m\in H$, we have $R_s h=h$ and

$$
4h=Fh,\qquad F=-(3I+2R_t+R_t^2)(R_t-R_s).
$$

Here $R_t-R_s\in I_2$, and the first factor
belongs to $I_1$ because $R_t^2-I\in I_1$.
Consequently $F\in I_3$. The same conclusion holds
if the action of $P$ lies in $I+I_3$, regardless
of the square of the shifting action.

Pass the relation to the homocyclic quotient
$A/2^aA$. The induced $F$ has image in eight times
that quotient, so it lowers element orders by at
least three powers of two there. The relation
$4h=Fh$ forces $4h=0$ in the quotient. In $A$ this
means $4h\in 2^aA$, which has exponent dividing
$2^w$. Thus $2^{w+2}h=0$ and $s^{m2^{w+2}}\in K$.
For a homocyclic section this gives a factor of
four. With bounded spread it gives a factor
independent of rank, absolute exponent and the
size of the action image.

### Large gaps between cyclic exponents need only a factor of four

Keep the relation $4h=Fh$ with $F(A)\subseteq 8A$.
Write the distinct cyclic exponents of $A$ as
$a_1<\cdots<a_d$, so that the cyclic orders are
$2^{a_i}$. Cut this list into consecutive blocks,
ending a block at $a_j$ by passing from the current
power subgroup to $2^{a_j}A$. More precisely, the
block from $a_i$ to $a_j$ corresponds to
$2^{a_{i-1}}A/2^{a_j}A$, with $a_0=0$.
Its cyclic summands have exponent spread at most
$a_j-a_i$: summands of order larger than $2^{a_j}$
are truncated at the upper endpoint of the block.

The endomorphism $F$ preserves every power subgroup
and sends it into eight times itself. The equation
also holds after multiplying $h$ by any integer.
Thus if a multiple of $h$ lies in $2^{a_{i-1}}A$,
the preceding bound sends it into $2^{a_j}A$ on
multiplying by $2^{2+a_j-a_i}$. Iterating across the
blocks gives $2^E h=0$, with $E$ the sum of those
block costs. A gap $a_{i+1}-a_i$ contributes its
actual size if internal to a block and contributes
two if used as a cut. Choosing the cheaper option
at every gap gives

$$
E=2+\sum_{i=1}^{d-1}\min(2,a_{i+1}-a_i).
$$

In particular, $E\le 2d$, independently of the
size of the gaps. The same relation therefore gives
$s^{m2^E}\in K$ on this abelian layer, even when
its exponent spread is arbitrarily large.

### The linear relation has a sharp bound from increasing exponent chains

The relation $4h=Fh$ with $F(A)\subseteq 8A$ gives a
more precise bound. For a step of size $u$ between
cyclic exponents, assign weight $w(u)=\min(u-1,2)$.
Let $W$ be the maximum total weight of a strictly
increasing chain of cyclic exponents of $A$, allowing
a one-term chain of weight zero. Then $2^{2+W}h=0$.
In particular, each upward step of size one contributes
zero, a step of size two contributes one, and any
larger step contributes two.

To prove the bound, write $A$ as a direct sum of
cyclic groups with exponents $a_i$, now including
multiplicities. Lift $F$ to an integer matrix whose
entry in row $i$, column $j$ is divisible by
$2^{\max(3,a_i-a_j)}$. Divisibility by eight comes
from the image condition, and the other divisibility
comes from the order of the source generator.
Write this matrix as $4G$. Every entry of $G$
is even. If $x$ is an integer representative of
$h$ and $z=(I-G)x$, then $z_i$ is divisible by
$2^{\max(a_i-2,0)}$. The inverse of $I-G$, modulo
the largest cyclic order, is the finite geometric
sum in $G$. In a term of $G^kz$ contributing to
coordinate $i$, the valuation is at least $a_i-2$
minus the sum of step weights along its chain of
indices. This follows by adding the entry bounds
$\max(1,a_i-a_j-2)=a_i-a_j-w(a_i-a_j)$.

The weight of any chain is at most $W$. Delete
zero-size steps, which have negative weight.
Adjacent steps with opposite signs can be replaced
by their sum without decreasing the weight:
$w(u)+w(v)\le w(u+v)$ when $uv<0$. If $u+v\le3$
this follows by bounding the summands by $u-1$
and $v-1$. Otherwise the positive step contributes
at most two and the negative step contributes less
than zero. After these replacements the chain is
monotone. A decreasing chain has negative weight,
and an increasing chain has weight at most $W$.
Thus each coordinate of $x$ is killed modulo its
cyclic order by $2^{2+W}$.

If all cyclic exponents are at least two, the bound
is attained for the linear relation. Choose a chain
attaining $W$. Send each chain generator to the
next one multiplied by $2^{\max(3,u)}$, where $u$
is the gap, and send the last generator and all
unused generators to zero. Starting with first
coordinate $2^{a_{\mathrm{first}}-2}$, take each
successive coordinate to be the previous one
multiplied by $2^{\max(1,u-2)}$. This gives
$4h=Fh$, and the order of the last coordinate is
$2^{2+W}$. This sharpness concerns the linear
relation on the abelian section, without requiring
the endomorphism to arise from a shifted quartic.

### Bounded action order bounds the displacement directly

Let $T$ be an automorphism of a finite abelian
2-group $A$ with $(T-I)A\subseteq 4A$. Put
$U=T-I$ and $B=U(A)$. Then

$$
(T^2-I)A=(2U+U^2)A=2B.
$$

For the second equality, $U^2(A)\subseteq 4B$.
Thus $C=(2U+U^2)A$ is contained in $2B$, and
$2B=C+4B$. The finite 2-group $2B/C$ is its own
double, so it is zero. Applying this argument
successively to the powers of $T$ gives
$(T^{2^k}-I)A=2^k B$. In particular the order
of $T$ is exactly the exponent of $B$.

The same order equality holds if $U$ belongs to
$J_2$ instead. For each $a\in A$, put $b=Ua$.
If $b$ has order at least four, $Ub$ has strictly
smaller order than $2b$, hence $2b+Ub$ has exactly
the order of $2b$. If $b$ has order at most two,
both terms vanish. Thus squaring $T$ halves the
displacement exponent, down to one. Since
$2U+U^2\in J_2$, this argument iterates.

Now suppose the action image of $P$ on the
abelian section $A=H/K$ has exponent dividing
$2^k$ and its displacements lie in $I_2$ or $J_2$.
At strict majority quartic density, again choose
a passing representative $t$ with zero norm.
For $s\in Pj$, $R_t-R_s=(R_tR_s^{-1}-I)R_s$.
The first factor is the displacement of an
action from $P$, so the image has exponent
dividing $2^k$. For $h=s^mK$ with $s^m\in H$,
the norm expansion gives

$$
4h=-(3I+2R_t+R_t^2)(R_t-R_s)h.
$$

The right side is killed by $2^k$. Thus
$s^{m2^{k+2}}\in K$, without a restriction on
the cyclic exponent spread or the square of the
shifting action. For example, an action factoring
through a cyclic group of order four costs at
most a factor of sixteen under the displacement
condition.

### A central shifting action gives a factor-eight lift

Let the action $J$ of $j$ on the abelian section
$A=H/K$ have order dividing four and centralize the
action image of $P$. Suppose the displacements of
the action of $P$ lie in $I_2$ or $J_2$. A strict
majority of $Pj$ passes the quartic test. For a
passing element $xj$ with induced action $TJ$,
$(TJ)^4=I$ implies $T^4=I$. By the displacement
identity above, this is equivalent to
$4(T-I)A=0$, or equivalently to $T$ acting
trivially on $4A$. The actions with this property
form a subgroup. Since their preimage contains
more than half of $P$, all actions of $P$ have it.

Products of two displacements now vanish: if
$U=T-I$ and $V=S-I$, then in the $I_2$ case
$V(A)\subseteq 4A$ and $U(4A)=0$. In the $J_2$
case the image of $V$ has exponent at most four
and $U$ kills every such element. Hence $UV=VU=0$ and all
actions of $P$ commute. Together with the centrality
of $J$, this makes the actions $R_s,R_t$ of any
two elements of $Pj$ commute. For
$D=R_t-R_s=(R_tR_s^{-1}-I)R_s$ we have
$D^2=0$ and $4D=0$.

Choose as before a majority representative $t$
whose action has zero norm, and put $h=s^mK$
for any $s^m\in H$. Since $R_s h=h$ and $D$
commutes with $R_s$, the quartic norm expansion
simplifies to $0=4h+6Dh$. Multiplying by two
gives $8h=0$. Thus $s^{8m}\in K$ for every
such $s$, with no bound assumed on the action
exponent, rank or cyclic exponent spread.

### A central squared action also gives a factor-eight lift

Let $J$ have order dividing four and suppose $J^2$
centralizes the action image of $P$ on $A=H/K$.
Assume the actions of $P$ have displacements in
$J_2$, lowering orders by at least two powers of two.
Here the passing fraction is strictly above $3/4$.

Let $\theta(T)=JTJ^{-1}$. For a passing element
with action $TJ$, we have
$(TJ)^4=(T\theta(T))^2=I$. By the displacement
order equality for $I+J_2$, the action $T\theta(T)$ is
trivial on $2A$. Consequently the induced $\theta$
inverts more than three quarters of the action
image on $2A$. An automorphism inverting that
fraction inverts the entire group. Indeed, for any
inverted element $x$, more than half of all $y$
have both $y$ and $xy$ inverted, so more than half
commute with $x$. Its centralizer must be the whole
group. The inverted elements therefore lie in the
center, which has size greater than half the group.
In an abelian group the inversion condition defines
a subgroup, which is again the whole group.

It follows that for every $s\in Pj$, $R_s^2$ agrees
with $J^2$ on $2A$. For a majority representative
$t$ with zero norm and $D=R_t-R_s$, the endomorphism
$R_t^2D-DR_s^2$ has image killed by two, since $J^2$
commutes with both actions. If $s^m\in H$ and
$h=s^mK$, the norm identity becomes

$$
0=4h+(4I+2R_t)Dh+e,\qquad 2e=0.
$$

If $h$ has order $2^n$ with $n\ge4$, the second
term is killed by $2^{n-3}$ because $D\in J_2$.
The same is true of $e$, while $4h$ has order
$2^{n-2}$. This is impossible. Hence $8h=0$ and
$s^{8m}\in K$. On a homocyclic section the
$J_2$ assumption is equivalent to displacement
image containment in $4A$.

### The squared-action lift can start on a power subgroup

It suffices for $J^2$ to centralize the action of
$P$ on $B=2^vA$. If the displacements on $B$ lower
orders by two powers of two, apply the preceding
proof there to $b=2^v(s^mK)$. The passing set on
the original coset still gives the inversion
density on the action image on $2B$, and the chosen
majority representative has zero norm on $B$ by
restriction. Thus $8b=0$ and $s^{m2^{v+3}}\in K$.

Alternatively, suppose the displacements on $B$
only have image contained in $4B$. The same
inversion-density proof uses the order equality
for $I+I_2$ in place of that for $I+J_2$.
It gives

$$
4b=Fb+e,\qquad F=-(4I+2R_t)(R_t-R_s)|_B,\qquad 2e=0.
$$

Now $F(B)\subseteq 8B$, and multiplying the
equation by two gives $4(2b)=F(2b)$. Apply the
increasing-chain bound to the cyclic exponents of
$B$. If their maximum chain weight is $W$, then
$2b$ is killed by $2^{2+W}$. This yields
$s^{m2^{v+3+W}}\in K$ on a mixed-exponent layer,
even when displacements do not lower element orders
by two. If $B$ is trivial, $s^{m2^v}\in K$ already.

### An abelian action on the doubled layer only needs a majority

In the preceding squared-action argument, suppose
the image of $P$ on $2B$ is already abelian, where
$B=2^vA$ and $J^2$ centralizes the action on $B$.
Then the density hypothesis drops to a strict
majority. Conjugation by $J$ gives an automorphism
$\theta$ of the action image on $2B$. The map
$T\mapsto T\theta(T)$ on that image is a
homomorphism by commutativity. For each passing
element it is one, by the displacement order
equality on $B$ and $(T\theta(T))^2=I$ there.
The kernel therefore has more than half the
image and is the whole image. This supplies the
same agreement of all shifted squared actions
with $J^2$ on $2B$ as in the higher-density
proof. The power bounds $2^{v+3}$ in the
order-lowering case and $2^{v+3+W}$ in the
image-containment case follow unchanged.

Only the doubled layer needs the abelian action.
Equivalently the commutator of any two actions of
$P$ on $B$ may be nontrivial, provided it acts
trivially on $2B$. The majority representative
still comes from the original coset, so both
conditions use the same passing set.

### Bounded action commutators give a usable layer depth

Let $G$ be the image of $P$ on $A$, and let $J$
normalize $G$ with $J^4=I$. Suppose the displacements
of $G$ belong to $J_2$ or all belong to $I_2$.
Assume the derived subgroup $G'$ has exponent
dividing $2^c$ and each commutator $[J^2,T]$ for
$T\in G$ has order dividing $2^b$. The order
equality for displacements shows that $G'$
acts trivially on $2^cA$. Each $[J^2,T]$ lies in
$G$ by normalization, so it acts trivially on
$2^bA$ by the same equality.

Set $v=\max(0,b,c-1)$ and $B=2^vA$.
Then $J^2$ centralizes the action on $B$, and
the image on $2B$ is abelian. The displacements
retain their $J_2$ or $I_2$ property on $B$.
The preceding majority argument therefore gives
$s^{m2^{v+3}}\in K$ in the order-lowering case,
or $s^{m2^{v+3+W}}\in K$ in the image-containment
case, with $W$ the chain weight on $B$.
This trades exact commutation on $A$ for bounds
on the relevant action commutators, without a
bound on the exponent of $G$ itself.

### A majority bounds commutators of a class-two action image

Let an automorphism $\theta$ invert a fraction
$\delta>1/2$ of a finite class-two 2-group $Q$.
On the abelianization, the inverted elements form
a subgroup. Their density there is at least
$\delta$, so $\theta$ acts by inversion on the
entire abelianization. Hence $q(x)=x\theta(x)$
lies in $Q'$ and is central. Collection gives

$$
q(xy)=q(x)q(y)(xyx^{-1}y^{-1}).
$$

For each fixed $x$, a fraction at least $2\delta-1$
of the elements $y$ have both $y$ and $xy$ inverted.
For these $y$, the commutator $xyx^{-1}y^{-1}$
equals $q(x)^{-1}$. The commutator map in $y$ is a
homomorphism into the center, so each nonempty fibre
has relative size equal to the reciprocal of the
image order. Its image therefore has order at most
$1/(2\delta-1)$. Let $2^c$ be the largest power of
two up to that bound. Every commutator has order
dividing $2^c$. Since $Q'$ is abelian, its exponent
also divides $2^c$.

Apply this to the action image of $P$ on $2A$ when
that image has class at most two and $J^2$ centralizes
the action on $A$. With displacements in $J_2$ or
$I_2$, a passing shifted element yields an inverted
action on $2A$ as above. The action commutator bound
now follows from the original majority margin:
the commutators act trivially on $2^{c+1}A$ by the
displacement order equality. The doubled layer of
$B=2^c A$ thus has abelian action. The resulting power
factor is $2^{c+3}$ in the order-lowering case and
$2^{c+3+W}$ in the image-containment case, where $W$
is the chain weight on $B$ if $B$ is nontrivial.

### The majority margin gives a lift in every action class

The class-two restriction can be dropped, at the cost
of a larger exponent bound. Let an automorphism
$\theta$ of any finite 2-group $Q$ invert a fraction
$\delta>1/2$. For each $x\in Q$, a fraction at least
$2\delta-1$ of $y$ have both $y$ and $xy$ inverted.
For every such $y$, the equality
$\theta(x)y^{-1}=y^{-1}x^{-1}$ gives
$\theta(x)=y^{-1}x^{-1}y$. The set of solutions
to the latter equation is one coset of the
centralizer of $x$. Thus each conjugacy class
has size at most $1/(2\delta-1)$.

Put $c=\lfloor\log_2(1/(2\delta-1))\rfloor$.
Vaughan-Lee's bound for a finite 2-group with
conjugacy classes of size at most $2^c$ gives
$|Q'|\le 2^{c(c+1)/2}$, so the same number bounds
the exponent of $Q'$. [Vaughan-Lee's bound, stated in Skutin's introduction](https://arxiv.org/pdf/1804.01745#page=1)

As before, when $J^2$ centralizes the action on
$A$ and the displacements belong to $I_2$ or
$J_2$, a passing shifted element yields an
inverted action on $2A$. Apply the conjugacy
bound to that action image, with $\delta$ at
least the original passing fraction. Its
commutators act trivially on $2^{d+1}A$ for
$d=c(c+1)/2$ by the displacement order equality.
Thus the majority lift on $B=2^dA$ gives the
factor $2^{d+3}$ in the order-lowering case and
$2^{d+3+W}$ in the image-containment case, where
$W$ is the chain weight on $B$ if $B$ is nontrivial.
The class-two proof keeps the smaller value $d=c$
in its setting.

### Both displacement bounds give the linear depth in every class

Suppose every action displacement belongs to both
$I_2$ and $J_2$. For two actions $T,S$, let
$D=T-S$ and let $2^e$ be the exponent of $D(A)$.
Then

$$
T^2-S^2=2D+D(T-I)+(S-I)D.
$$

The image of $D(T-I)$ lies in $4D(A)$ because
$(T-I)A\subseteq 4A$. The image of $(S-I)D$
is killed by $2^{\max(e-2,0)}$ by the order-drop
condition. Thus the image of $T^2-S^2$ has
exponent exactly $2^{\max(e-1,0)}$: for $e\ge2$,
choose an input where $D$ attains its maximum
order, and the two error terms have smaller order
than $2D$ there. For $e\le1$, all terms vanish.
Both displacement hypotheses survive squaring, so
if $T^{2^c}=S^{2^c}$, the image of $T-S$ has
exponent dividing $2^c$.

Now let $Q$ be the action image on $2A$ in the
preceding majority argument. Every conjugacy class
has size at most $2^c$. For each $T\in Q$, the
orbit of any element under conjugation by $T$ has
power-of-two size at most $2^c$, so $T^{2^c}$ is
central. Therefore $T$ and any conjugate $STS^{-1}$
have equal $2^c$-th powers. The difference bound
implies their difference kills $2^c(2A)$, hence the
action on $2^{c+1}A$ is abelian.

With $J^2$ centralizing the action on $A$, this
gives the power factor $2^{c+3}$ in every action
class, using the same $c$ from the density margin.
It bypasses the estimate on the order of the
derived subgroup. In particular, on a homocyclic
section the two displacement conditions are
equivalent, so the linear depth needs no extra
action assumption.

### Homocyclic quotients give a mixed-exponent bound from image containment

Assume the same centrality of $J^2$ and passing
fraction $\delta>1/2$, and write
$c=\lfloor\log_2(1/(2\delta-1))\rfloor$.
Suppose only the image-containment condition
$(T-I)A\subseteq 4A$ for all actions $T$ of $P$.
If the smallest cyclic exponent of $A$ is $a$,
the quotient $A/2^a A$ is homocyclic. Both its
image-containment and order-drop conditions hold,
so the preceding linear-depth argument applied
there gives $s^{m2^{c+3}}K\in 2^a A$.
If $A$ has exponent spread $w$, a further factor
of $2^w$ kills this image. Thus
$s^{m2^{c+3+w}}\in K$ without the order-drop
hypothesis on the original mixed-exponent layer.

The same argument can be applied successively in
the power subgroups of $A$. Image containment is
preserved under restriction to $2^iA$ and under
quotients. The original passing set still supplies
the density on every induced action image, and its
majority representative has zero norm on all
sections. If the distinct exponents of $A$ are
$a_1<\cdots<a_d$, cut the list into consecutive
blocks as above. The block from $a_i$ to $a_j$
costs a factor $2^{c+3+a_j-a_i}$. Cutting at a gap
whenever it exceeds $c+3$ yields a total factor
$2^E$, where

$$
E=c+3+\sum_{i=1}^{d-1}\min(c+3,a_{i+1}-a_i).
$$

This is bounded in terms of the number of distinct
cyclic exponents and the majority margin, even
when the largest cyclic exponent is unbounded.

### Linearizing the norm removes the centrality assumption

Let $\delta>1/2$ be the passing fraction, and assume
only that the displacements of the $P$-action on
$A=H/K$ belong to $J_2$. Put
$c=\lfloor\log_2(1/(2\delta-1))\rfloor$. Then
for every $s\in Pj$ with $s^m\in H$ one has
$s^{m2^{c+2}}\in K$. The action $J$ need not
centralize the action of $P$, and neither does $J^2$.

Write $N(R)=I+R+R^2+R^3$. For $x\in P$, the
action on $A$ of $xj$ is $(I+D_x)J$, with
$D_x\in J_2$. The map $x\mapsto D_x\bmod J_3$
is a homomorphism to the additive group of
$J_2/J_3$, because multiplication of two
displacements lands in $J_4\subseteq J_3$.
Expanding the norm modulo $J_3$ leaves only the
constant and linear terms in $D_x$, including
when the actions do not commute. Thus the norm
as a function of $x\in P$ is a fixed offset
plus an additive homomorphism modulo $J_3$.

Fix $s$ and put $h=s^mK$, of order $2^e$.
We can assume $e\ge3$. Evaluate the norms on $h$
modulo $A[2^{e-3}]$. The resulting function of
$x\in P$ is still a fixed offset plus a
homomorphism. It is constant on right cosets
of $H$ in $Pj$, since $H$ acts trivially on
$A$. At $s$ its value is the image of $4h$,
which is nonzero. Therefore at least half of
$Pj$ has a nonzero evaluated norm. On each
such right coset, the action norm on $h$
has order at least $2^{e-2}$. If the coset
contains a passing representative, the
projected passing set is its norm kernel;
the original passing fraction there is at most
$2^{-(e-2)}$. A coset without a passing point
satisfies the same upper bound.

Consequently $\delta\le 1/2+2^{1-e}$, forcing
$e\le c+2$. In particular, above three quarters
the lift costs a factor of four. For the
image-containment condition $(T-I)A\subseteq 4A$,
apply this result in the homocyclic quotients of
successive power subgroups as above. The mixed
bound given there holds with $c+2$ in place of
$c+3$, again without any centrality assumption.

For the image-containment case there is a sharper
direct bound. Reduce the norm modulo the ideal of
endomorphisms with image in $8A+A[2^c]$. This is a
two-sided ideal because $8A+A[2^c]$ is preserved
by every endomorphism. The same linearization holds:
now $D_x\in I_2$, and the terms with two
displacements have image in $16A$. If the reduced
norm is not identically zero, it is nonzero on
at least half the shifted coset. For a right coset
of $H$ with nonzero reduced norm, the norm image
contains an element of order at least $2^{c+1}$,
since it is not contained in $A[2^c]$. The
passing fraction there is at most $2^{-(c+1)}$.
This would give $\delta\le1/2+2^{-(c+2)}$, contrary
to the definition of $c$. Therefore every norm
has image in $8A+A[2^c]$.

On $B=2^c A$, every norm $N(R_s)$ now has image in
$8B$. For $h=s^mK$, the element $b=2^c h$ is
fixed by $R_s$, so $4b=N(R_s)b$. The sharp
linear-relation bound applies with the maximum
chain weight $W$ of the cyclic exponents of $B$.
It gives $s^{m2^{c+2+W}}\in K$, or a factor of
$2^c$ when $B$ is trivial. This avoids multiplying
separate lift factors for every block of
cyclic exponents.

### Powerful lower central sections give a shorter coset descent

Let $P$ be a finite powerful 2-group of nilpotency
class $\ell$. Each lower central subgroup $\gamma_i$
is powerfully embedded, so $[\gamma_i,P]\subseteq
\gamma_i^4$. On any abelian quotient of $\gamma_i$,
the displacements of the $P$-action therefore lie
in four times the quotient. [Abdollahi and Traustason, powerful lower central subgroups](https://paperzz.com/doc/6973354/on-locally-finite-p-groups-satisfying-an-engel-condition)

Use the coarser series

$$
P=\gamma_1\ge\gamma_2\ge\gamma_4\ge\gamma_8\ge\cdots.
$$

Each quotient $\gamma_i/\gamma_{2i}$ is abelian,
since $[\gamma_i,\gamma_i]\subseteq\gamma_{2i}$,
and is invariant under the shifting action. The
first quotient $P/P'$ has the full quartic law at
any strict majority density, because its quartic
norm is an additive homomorphism after translation
by a passing representative. Thus $s^4\in\gamma_2$
for every $s\in Pj$. Apply the image-containment
lift to each subsequent quotient. The density is
always that of the original coset.

For example, if all the subsequent quotients in
this series are homocyclic and the passing fraction
is above $3/4$, then
$s^{4^{\lceil\log_2(\ell+1)\rceil}}=1$ throughout
the coset. This exponent is polynomial in the
nilpotency class. At any fixed majority margin, the
initial factor is still four and the subsequent
factors are at most $2^{c+2}$, with $c$ as above.
For mixed-exponent quotients the corresponding
chain-weight factors can be used instead.

There is a separate useful two-layer case: if
$P$ is metabelian and $P'$ is homocyclic, apply the
lift directly from $P'$ to one, using powerful
embedding of $P'$. This gives the coset
sixteenth-power law above $3/4$, independently of
the nilpotency class and with no condition on the
square of the shifting action.

### The linearized density bound for arbitrary shifted powers

Let $A=H/K$ be an abelian $p$-group section normal in
$\langle P,j\rangle$. Write $J_a$ for the endomorphisms
that lower element orders by at least $a$ powers of $p$.
For a positive integer $n$, set $\nu=v_p(n)$ and assume
each $P$-action displacement lies in $J_a$ with
$2a\ge\nu+1$. Let $\delta>1/p$ be the fraction of $s\in Pj$
with $s^n=1$. Then for every $s^m\in H$,

$$
s^{m p^{\nu+c}}\in K,\qquad
c=\left\lfloor\log_p\frac{1-1/p}{\delta-1/p}\right\rfloor.
$$

Indeed, reduce the norm $N_n(R)=I+R+\cdots+R^{n-1}$
modulo $J_{\nu+1}$. Terms with two displacements vanish,
and the displacement of a product is the sum of the
displacements modulo the same ideal. Thus, for $R$
ranging over the actions of $Pj$, the norm is a constant
plus an additive homomorphism into the quotient ring.

Fix $h=s^mK$ of order $p^e$, with $e>\nu$.
Evaluate the reduced norm on $h$ modulo
$A[p^{e-\nu-1}]$. At the action of $s$, the norm
is $nh$, whose image is nonzero. Its zero fibre
therefore has fraction at most $1/p$, since a nontrivial
image of the homomorphism has order at least $p$.
On the complementary fraction, at least $1-1/p$,
the norm image has an element of order at least
$p^{e-\nu}$. Every right coset of $H$ with that
action has at most $p^{\nu-e}$ passing fraction, by
translating by a passing representative if one exists.
Averaging gives $\delta\le 1/p+(1-1/p)p^{\nu-e}$,
hence $e\le \nu+c$. This includes the quartic result
as $p=2$, $n=4$, $a=2$, and uses no centrality of
the shifting action.

### Higher differences handle shallower displacements

Keep the shifted $n$-th power test on an abelian
$p$-group section and assume the displacements
belong to $J_a$ for any $a\ge1$. Let
$d=\lfloor\nu/a\rfloor$ with $\nu=v_p(n)$.
The reduced norm modulo $J_{\nu+1}$ now has
vanishing $(d+1)$-fold right differences on $P$.
Indeed, write each term as a product of the
action $T_x$ of $x\in P$ and the fixed action
$J$. Replacing $x$ by $xg$ replaces each $T_x$
by $T_x(I+D_g)$. On subtracting the original
term, every remaining term has at least one
inserted displacement $D_g$. Iterating differences
preserves the inserted factors and adds at least
one each time. Any product with $d+1$ such
factors belongs to $J_{\nu+1}$.

On any finite group, a nonzero function into an
additive group with vanishing $(d+1)$-fold right
differences is nonzero on at least fraction
$2^{-d}$ of its arguments. For $d=0$ it is
constant. Otherwise either it is constant or
some first difference is nonzero, with difference
degree at most $d-1$. Its support lies in the
union of the original support and a translate,
which proves the bound by induction.

For $h=s^mK$ of order $p^e$, $e>\nu$, apply this
to the reduced norm evaluated on $h$ modulo
$A[p^{e-\nu-1}]$. It is nonzero at $s$, and
on its support each norm contains a value of
order at least $p^{e-\nu}$. By the right-coset
count the passing density satisfies

$$
\delta\le 1-2^{-d}+2^{-d}p^{\nu-e}.
$$

Thus a fixed density above $1-2^{-d}$ gives a
uniform literal power lift even with these
shallower order drops. In the quartic case,
$a=1$ gives $d=2$. Above three quarters the
factor is bounded in terms of the margin, and
above seven eighths the factor is four.

### Elementary abelian actions have a uniform norm bound at three quarters

Suppose $A=H/K$ is homocyclic of exponent $2^e$.
Let the action image of $P$ on $A$ be elementary
abelian, with displacements in $2\operatorname{End}(A)$.
Let $J$ have order dividing four and normalize
this image. If the quartic passing fraction is
above $3/4$, every shifted action norm has image
of exponent at most four.

For $e\ge4$ reduce the action to
$B=A/2^{e-2}A$. For each action $T$, the matrix
$E_T=(I-T)/2$ is well defined modulo $2^{e-2}$.
The relations $T^2=I$ and $TS=ST$ on $A$ give
$E_T^2=E_T$ and $E_TE_S=E_SE_T$ on $B$.
Simultaneously split by these commuting
idempotents. Every nonzero summand is free over
$\mathbb Z/2^{e-2}\mathbb Z$. On each summand the
operators $T=I-2E_T$ act by signs, yielding a
character of the action image. The characters
distinguish the simultaneous eigenspaces, and
$J$ permutes them by conjugation. Its orbits have
length one, two or four.

On a four-orbit, the norm $N(TJ)$ cannot vanish:
its four summands send a vector into four
distinct character spaces, with one summand
equal to the original vector. On a two-orbit,
the norm vanishes only when $(TJ)^2=-I$
on both spaces, by considering the two
components of $(I+TJ)(I+(TJ)^2)$. The square
is $J^2$ multiplied by the product of the
two distinct characters of $T$, a nontrivial
sign. At most half of the actions can satisfy
the condition, since the nonzero spaces have
exponent at least four. On a one-orbit, the
norm depends only on the sign of that character.
If it fails for a realized sign, it fails on
at least half the action image.

In all these failure cases the reduced norm is
nonzero on at least half of $Pj$. In each right
coset of $H$ with nonzero reduced norm, the
quartic passing fraction is at most one half.
This would give density at most $3/4$. Thus
every norm is zero on $B$ and its image on $A$
lies in $2^{e-2}A$. For $e=3$, all norms are
the same modulo two because the $P$-actions
are the identity there. At least one right
coset has a passing majority and hence zero
norm, giving the desired image bound in this
case too. For $e\le2$ it holds by exponent.

In the split model where $P=A\rtimes G$, $j$
preserves the complement $G$, and the shifted
coset of the complement satisfies the quartic
law, this gives the sixteenth-power law:
the fourth power is $N(TJ)a$ on the $A$-coordinate.

### The elementary abelian split bound improves to eight

The character decomposition above also shows that
the norm images have exponent at most two. For
$e\ge4$ the density argument excludes every orbit
of length two or four. Thus $J$ preserves every
simultaneous eigenspace on $A/2^{e-2}A$ and
commutes with every $E_T$ modulo $2^{e-2}$.
Since $T=I-2E_T$, it commutes with every $T$
modulo $2^{e-1}$.

Work in that larger quotient $A/2^{e-1}A$.
Choose an action $R$ of a majority representative
with zero norm. It commutes with the image of
$P$ there. For each action $T$, using $T^2=I$
gives

$$
N(TR)=(I+TR)(I+R^2)=(T-I)R(I+R^2).
$$

The zero-norm actions correspond to the subgroup
of $T$ fixing the image of $R(I+R^2)$ pointwise.
If that subgroup is proper, at least half the
coset has nonzero reduced norm, making the
overall passing fraction at most $3/4$. Thus
all norms vanish in the larger quotient.

For $e=3$, the norm is already affine in the
displacement modulo four, because each
displacement is divisible by two. Its zero set
is a coset of a subgroup, and the same density
argument forces it to be the whole coset.
For $e=2$, all norms are equal modulo two and
at least one is zero there. These cases complete
the bound. Consequently every fourth power in
the split model is killed by squaring, giving
the eighth-power law.

An exact matrix screen on $(\mathbb Z/16)^2$ and
$(\mathbb Z/32)^2$ checked the case of two
independent commuting involutions congruent to
the identity modulo two, with the shift swapping
them and having zero norm. In the two moduli
respectively, 3,072 and 12,288 ordered choices
had at least three zero action norms. None
had a norm image of exponent greater than two.

### Exponent sixteen and higher give the full split quartic law

Under the elementary abelian action hypotheses,
assume $e\ge4$. The previous proof gives two
facts on the original homocyclic module: all
norm images lie in $A[2]$, and $J$ commutes
with every action $T$ modulo $2^{e-1}$.
Choose a majority representative in place of
$j$, so that $N(J)=0$. This replacement
multiplies $J$ by an action of $P$ and preserves
the commutation modulo $2^{e-1}$.

Write $C_T=JT-TJ$. Its image lies in $A[2]$
and it kills $2A$. Every $T$ acts trivially
on $A[2]$, by congruence to the identity modulo
two and homocyclicity. Since $T^2=I$, expansion
gives

$$
N(TJ)=(T-I)(J+J^3)+(I+J)C_TJ.
$$

The second term is additive under multiplication
of $T$: in $C_{TS}=C_TS+TC_S$, the factors $S$
and $T$ can be removed because $C_T$ kills $2A$
and $T$ fixes $A[2]$. The first term is also
additive. Its image lies in $A[2]$ because both
the full norm and the second term do. Thus the
cross term $(T-I)(S-I)(J+J^3)$ vanishes.

The full norm is therefore a homomorphism
from the action group to the additive
endomorphisms. If nonzero, its kernel has
index at least two, and the same coset count
would bound the passing fraction by $3/4$.
Hence every norm is zero. In the split model
with a quartic law on the shifted complement,
the original shifted coset satisfies the full
quartic law for $e\ge4$.

### The remaining small exponents also give full quartics

For $e=3$, the matrices $E_T=(I-T)/2$ still
give commuting idempotents modulo two. The norm
vanishes modulo four everywhere by its affine
dependence on the displacement modulo four and
the density above $3/4$. Choose a majority
representative for $J$ as before. Comparing
$N((I-2E_T)J)$ and $N(J)$ modulo four, dividing
the difference by two, and reducing modulo two
gives the identity

$$
\sum_{i=1}^{3}\sum_{k=1}^{i} J^{i-k} E_T J^k=0.
$$

Take a vector $v$ in a simultaneous character
space and follow its orbit under $J$ modulo two.
The coefficient of $J^i v$ in this sum is the
sum of the $E_T$-eigenvalues at the first $i$
spaces visited after leaving the starting space.
On an orbit of length four, the term at $Jv$
is isolated, and some $T$ has eigenvalue one
there. On an orbit of length two, the term at
$J^2v$ is isolated, and its coefficient is
one for a $T$ distinguishing the two characters.
Both possibilities contradict the identity.

Thus $J$ fixes each space, commutes with
$E_T$ modulo two, and commutes with $T$ modulo
four. That is precisely the commutation modulo
$2^{e-1}$ used in the full-norm argument above.
Since every norm image is already killed by two,
that argument proves full vanishing for $e=3$
as well. For $e=2$, affine dependence modulo
four is affine dependence on the full module,
so the density argument alone gives full
vanishing. For $e=1$ all $P$-actions are
trivial and all norms agree. Thus the split
quartic law above $3/4$ holds for every
homocyclic exponent under the elementary
abelian action hypotheses.

### A nonsplit abelian extension has a bounded coset exponent

Let $A$ be an abelian $j$-invariant normal subgroup
of $P$, and suppose $P/A$ is abelian. Write $G$
for the induced action of $P$ on $A$. Assume $G$
has exponent dividing $2^k$ and its displacements
belong to $I_2$ or all belong to $J_2$.
Then the subgroup $D=[A,P]$ has exponent dividing
$2^k$. Indeed it is the sum of the displacement
images of actions from $G$, and each image has
exponent dividing the action order by the order
equality above.

The quotient $P/D$ has class at most two, because
$A/D$ is central and $P/A$ is abelian. The image
of $Pj$ there has quartic passing fraction at
least the original one, by equal quotient fibres.
If the original fraction is above $3/4$, the
class-two fibre gap gives the full quartic law in
that quotient. Hence $s^4\in D$ for every $s\in Pj$,
and

$$
s^{2^{k+2}}=1.
$$

For example, if the action is elementary abelian
and $A$ is powerfully embedded, then $k=1$ and
the coset satisfies the eighth-power law. This
uses the abelian quotient and bounded displacement
orders without a splitting or a homocyclic
hypothesis on $A$.

### Powerful nonsplit extensions can satisfy the full quartic law

In the preceding setting, assume also that $P$ is
powerful. Since $[A,P]$ has exponent dividing
$2^k$, every element of $2^k A$ is central in $P$.
Therefore the sufficient condition
$P^4\subseteq 2^k A$ places $P'\subseteq P^4$
in the center. The class-two fibre gap applies
directly to $P$. A passing fraction above $3/4$
then gives the full quartic law even in the
nonsplit extension.

For example, the condition holds if the action on
$A$ is elementary abelian, its displacements
satisfy either of the preceding conditions, and
$P/A$ is elementary abelian. Indeed $x^2\in A$
and $x^4\in 2A$ for all $x\in P$, while every
displacement on $A$ is killed by two. This
works for mixed exponents and for arbitrary
shifting action preserving $A$.

More generally, if $P/A$ has exponent dividing
$2^r$, then $P^{2^{r+k}}\subseteq 2^k A$ is
central. Since the lower central terms of a
powerful group satisfy
$\gamma_i(P)\subseteq P^{4^{i-1}}$, this gives
class at most $1+\lceil(r+k)/2\rceil$. It
yields the same full quartic conclusion at
the density threshold for that nilpotency
class.

### A shift fixing the displacement subgroup gives full quartics

Let $A$ be abelian and normal in $\langle P,j\rangle$,
let $P/A$ be elementary abelian, and assume $j^4=1$.
Suppose conjugation by $j$ is trivial on $P/A$,
$D=[A,P]$ has exponent at most two, and conjugation
by $j^2$ is trivial on $D$. Then a quartic passing
fraction above $3/4$ gives the full quartic law.
No powerfulness or splitting is needed.

Write $\theta=\operatorname{Ad}(j)|_P$ and $J=\theta|_A$.
For each $x\in P$ the element $x\theta(x)$ belongs
to $A$, since $\theta$ fixes the quotient and the
quotient has exponent two. In additive notation
on $A$ the fourth power is

$$
(xj)^4=(I+J^2)\bigl(x\theta(x)\bigr).
$$

The map $I+J^2$ kills $D$, so it factors as a
homomorphism from $A/D$ to $A$. In $P/D$ the
subgroup $A/D$ is central and the quotient by it
is elementary abelian. Write
$f(x)=x^{-1}\theta(x)\in A$. Modulo $D$, $f$ is
a homomorphism because its values are central.
Also the square map $x\mapsto x^2\bmod D$ takes
values in $A/D$ and has vanishing third right
differences: the first difference is the sum of
the fixed square and a commutator homomorphism,
by class-two collection. Therefore
$x\theta(x)=x^2f(x)$ modulo $D$ has the same
degree bound. Composing with the factored map
$I+J^2$ gives vanishing third differences of
the original fourth-power map into $A$.
A nonzero map of degree at most two has support
at least one quarter by the difference argument
above. The strict density forces the map to vanish.

### Only the third lower-central subgroup needs to be cancelled

Keep $P/A$ elementary abelian and the shifting
action trivial there. Write $C=\gamma_3(P)$.
Then $C$ lies in $A$, since $P/A$ is abelian.
The same full-quartic conclusion holds if
$(I+J^2)C=0$, even if the displacement subgroup
$[A,P]$ is larger or has unbounded exponent.
This condition asks for inversion by $J^2$ on
$C$ and includes the case where $C$ has exponent
two and $J^2$ fixes it.

Work in $P/C$, which has class at most two.
The square map into $A/C$ still has vanishing
third right differences. The displacement map
$f(x)=x^{-1}\theta(x)\bmod C$ need no longer
be a homomorphism, but

$$
f(xg)=T_{g^{-1}}f(x)+f(g)
$$

in additive notation, where $T_{g^{-1}}$ is
conjugation by $g^{-1}$ on $A/C$. Every product
of two action displacements on this section is
zero: the first takes values in $[A,P]C/C$,
which is central in $P/C$. Thus two right
differences of $f$ are constant and the third
vanishes. The map $x\mapsto x\theta(x)\bmod C$
is again the sum of two maps of degree at most
two. Since $I+J^2$ factors through $A/C$, the
original fourth-power map has degree at most
two. The density above $3/4$ makes it vanish.

### The quartic defect is confined to a squared-action image

Keep $P/A$ elementary abelian, with the shifting
action trivial there and $j^4=1$. For any $d\ge1$
define $E_d=(I+J^2)\gamma_{d+1}(P)\le A$. If the
quartic passing fraction is above $1-2^{-d}$,
then every shifted fourth power belongs to $E_d$.
In particular, if $E_d$ has exponent dividing
$2^b$, the entire coset satisfies $s^{2^{b+2}}=1$.
This only bounds the image of the relevant
lower-central term under $I+J^2$.

To see this, write $U_g=T_{g^{-1}}-I$ on $A$.
For $f(x)=x^{-1}\theta(x)$, the right difference
at $g$ is $f(g)+U_g f(x)$. Each $U_g$ sends
$\gamma_i(P)\cap A$ into $\gamma_{i+1}(P)\cap A$.
Consequently every $r$-fold difference of $f$
has values in $\gamma_r(P)\cap A$ for $r\ge1$:
the constant term begins in $A$, and the
variable term has one more displacement.

For $q(x)=x^2\in A$, the first difference at
$g$ is $q(g)+T_{g^{-1}}[g,x]$, where
$[g,x]=g^{-1}x^{-1}gx$. The map
$x\mapsto[g,x]$ satisfies the same crossed
homomorphism rule as $f$, and its values start
in $\gamma_2(P)$. Thus its $r$-fold differences
land in $\gamma_{r+1}(P)$, so the $r$-fold
differences of $q$ land in $\gamma_r(P)$.

It follows that the fourth-power map
$(I+J^2)(q+f)$ into $A/E_d$ has vanishing
$(d+1)$-fold right differences. The support
bound forces this projected map to vanish.
The argument uses $E_d$ as a subgroup of the
abelian target, without needing it to be normal
in the ambient group.

### Fixed-quotient cosets handle a nontrivial quotient action

Let $P/A$ be elementary abelian, with $A$ abelian
and invariant under $j$. Allow the action of $j$
on $P/A$ to be nontrivial. Let $B$ be the preimage
in $P$ of its fixed subgroup on $P/A$, and put
$r=[P:B]$. If the passing density exceeds
$1-2^{-d}/r$, every right coset of $B$ in $Pj$
has passing density above $1-2^{-d}$, since
all $r$ cosets have the same size.

Choose a passing representative $t$ in each.
It normalizes $B$, has $t^4=1$, and acts trivially
on $B/A$: the $P$-part of $t$ acts trivially on
the whole abelian quotient $P/A$. The previous
defect bound on $Bt$ therefore gives

$$
s^4\in (I+R_t^2)\gamma_{d+1}(B)
\qquad (s\in Bt),
$$

where $R_t$ is the action of $t$ on $A$.

There is a common target subgroup independent of
the choice of representatives. Write
$C=\gamma_{d+1}(B)\le A$. It is invariant under
$P$ and $j$, because $B$ is normal in their
generated group and $C$ is characteristic in $B$.
Since $t^2j^{-2}\in P$, the operators $R_t^2$
and $J^2$ agree on $C$ modulo $[C,P]$.
Hence every shifted fourth power belongs to
$(I+J^2)C+[C,P]$ inside the abelian subgroup $A$.
An exponent bound $2^b$ for this sum gives
$s^{2^{b+2}}=1$ throughout $Pj$.

### Quotient inversion replaces the elementary quotient hypothesis

The squared-action defect argument only needs
$x\theta(x)\in A$ for every $x\in P$. Equivalently,
the shift acts by inversion on $P/A$, which can
be an abelian group of arbitrary exponent. Write
$u(x)=x\theta(x)$, now without treating $x^2$ and
$x^{-1}\theta(x)$ as separate elements of $A$.
With the same commutator convention, collection
gives in additive notation on $A$

$$
u(xg)-u(x)=u(g)+T_{\theta(g)^{-1}}[g,\theta(x)].
$$

The commutator map in the second term is
a crossed homomorphism in $x$ and takes
values in $\gamma_2(P)\le A$. Its first
difference takes values in $\gamma_2(P)$,
and each subsequent difference moves down one
lower-central level, by the same displacement
calculation as above. Thus the $r$-fold
differences of $u$ take values in $\gamma_r(P)$
for $r\ge2$. The fourth power is $(I+J^2)u(x)$
when $j^4=1$. At density above $1-2^{-d}$,
every shifted fourth power therefore belongs to
$(I+J^2)\gamma_{d+1}(P)$.

The earlier fixed-space decomposition also
extends to arbitrary abelian $P/A$. Replace
the fixed subgroup by the inversion kernel
$\ker(I+\bar\theta)$ on that quotient, where
$\bar\theta$ is the induced action. Its
preimage $B$ is normal in $\langle P,j\rangle$,
and on $B/A$ every shifted representative
acts by inversion. If $[P:B]=r$ and the
passing fraction exceeds $1-2^{-d}/r$, apply
the preceding argument on each $Bt$. As
before the common defect target is
$(I+J^2)\gamma_{d+1}(B)+[\gamma_{d+1}(B),P]$.

### Homocyclic factors bound the split norm on mixed exponents

Let $A$ be abelian and suppose the $P$-action on it
is elementary abelian with every displacement having
image in $2A$. Keep the quartic passing fraction
above $3/4$, and assume the shifted quotient modulo
$A$ satisfies the quartic law. The latter holds
automatically if $P/A$ is abelian, by the majority
argument on the quotient.

Let $a_1<\cdots<a_d$ be the distinct cyclic exponents
of $A$, with $a_0=0$. Each section
$2^{a_{i-1}}A/2^{a_i}A$ is homocyclic, and the
displacement image condition passes to it. On a
homocyclic section that condition gives divisibility
by two in the endomorphism ring. The full norm
vanishing theorem for elementary abelian actions
therefore applies to each of these sections. It
uses the original passing density, since each
passing element also passes in the induced section.

For any $s\in Pj$, its norm $N=N(R_s)$ consequently
sends each power subgroup in this filtration into
the next, giving $N^d=0$. Also $R_s^4=I$ on $A$,
because $s^4\in A$ and $A$ is abelian. Hence
$N^2=4N$, and the norm image is killed by
$4^{d-1}$. In the split model where $j$ preserves
the complement and the shifted complement
satisfies the quartic law, $s^4$ is a norm
value, so $s^{4^d}=1$ throughout the coset.
For a nonsplit extension, $s^4\in A$ is fixed
by $R_s$. The relation $N(s^4)=4s^4$ in
additive notation therefore gives $s^{4^{d+1}}=1$.
Both bounds are independent of the gaps between
the cyclic exponents.

### Small exponent gaps reduce the norm-image bound

The mixed-exponent argument admits a sharper bound
when some consecutive gaps are small. Partition the
cyclic exponents of $A$ into consecutive blocks as
in the earlier power filtration. For a block
$a_i,\ldots,a_j$ with spread $w=a_j-a_i$, write
$V=2^{a_{i-1}}A$ and $U=2^{a_j}A$. The norm on
$V/U$ vanishes after passing to its homocyclic
quotient capped at the smallest exponent of the
block. Consequently its image on $V/U$ has
exponent dividing $2^w$. In other words,
$2^wN(V)\subseteq U$.

On the first block this directly sends any norm
value $h=N(a)$ into the next subgroup on
multiplying by $2^w$. For subsequent blocks use
$N(h)=4h$, which holds for every multiple of a
norm value because $N^2=4N$. Thus whenever the
current multiple lies in $V$, multiplying it by
$2^{w+2}$ puts it in $U$. Optimizing the cuts
shows that the norm image is killed by

$$
2^E,\qquad
E=\sum_{i=1}^{d-1}\min(2,a_{i+1}-a_i).
$$

A gap of size one therefore costs a factor of
two rather than four. For the split case the
coset power bound is $2^{E+2}$, and for the
nonsplit case it is $2^{E+4}$. The bound
applies with the same majority of quartics and
the same elementary abelian action hypothesis.

### Divisible displacements give full norms on mixed exponents

Let $A$ have arbitrary cyclic exponents and let the
$P$-action on it be elementary abelian. Suppose
$T-I\in2\operatorname{End}(A)$ for every action $T$,
and keep passing density above $3/4$. Then all
shifted quartic norms are zero on $A$.

Choose $E_T$ with $T=I-2E_T$. The operators $E_T$
induce well-defined commuting idempotents on
$B=A/A[4]$: different choices differ by a map
into $A[2]$, and the involution and commutation
relations give idempotence and commutation after
multiplying by four on $A$. Conjugation by $J$
permutes the simultaneous character spaces on $B$.
The reduced norms on $B$ rule out orbits of length
four and orbits of length two whose summands
have exponent at least four, by the same component
argument as in the homocyclic case.

It remains to rule out two-orbits of exponent-two
summands. All norms vanish modulo $4A$: they are
affine in the displacement in this quotient, so
if some reduced norm were nonzero then at least
half of the shifted coset would give a nonzero
norm there, forcing density at most $3/4$.
Subtracting the norm of $J$ from that of $TJ$
modulo $4A$ shows

$$
2\left(\sum_{i=1}^{3}\sum_{k=1}^{i} J^{i-k}E_TJ^k\right)(A)
\subseteq 4A.
$$

The sum without the factor two therefore induces
zero on
$V=B[2]/(B[2]\cap 2B)$. Indeed $2z\in4A$
implies $z\in2A+A[2]$, and $V$ is the quotient of
$A[8]$ by $A[4]+(2A\cap A[8])$.
An exponent-two character summand of $B$ survives
in $V$ because it is a direct summand. On a
two-orbit in $V$, the component at $J^2v$ in the
displayed sum is isolated and is nonzero for a
$T$ distinguishing the two characters. Thus no
such orbit remains. All $E_T$ commute with $J$
on $B$, and hence all $T$ commute with $J$
modulo $A[2]$.

Choose $J$ from a passing majority coset so that
$N(J)=0$ on $A$. The commutation modulo $A[2]$
makes the zero-norm test on $A/A[2]$ a pointwise
stabilizer condition, as in the homocyclic proof.
The density therefore puts every norm image in
$A[2]$. Finally every $T$ fixes $A[2]$, because
$T-I$ is twice an endomorphism. The commutator
operator $JT-TJ$ has image in $A[2]$ and kills
$2A$. These are exactly the conditions for the
full-norm formula above to be additive in $T$.
The density forces this additive norm to vanish,
which gives the full quartic law in the split
model without a restriction on cyclic exponents.

### A bounded-index divisible action gives full norms at higher density

Let $G$ be the $P$-action on the abelian kernel $A$
and $G_0=G\cap(I+2\operatorname{End}(A))$. This
is a normal subgroup of $G$, invariant under the
shifting action. Suppose $G_0$ is elementary abelian
and $[G:G_0]=r$. If the quartic passing fraction
exceeds $1-1/(4r)$, all shifted quartic norms on
$A$ vanish. Indeed, the preimage $P_0$ of $G_0$ in
$P$ contains $A$ and is normalized by $j$. Each of
the $r$ right cosets of $P_0$ in $Pj$ has passing
fraction above $3/4$. Choose a passing shift $t$
in each, then apply the divisible-displacement
theorem to $P_0t$ using $t$ in place of $j$.
This proves norm vanishing on every coset.
In the split setting the fourth powers are the
norm values, so the full quartic law follows.

The index has a bound depending only on cyclic
multiplicities if every displacement has image
in $2A$. Write the distinct cyclic exponents
as $a_1<\cdots<a_d$ with multiplicities $r_i$.
In a matrix entry from a cyclic summand of
exponent $a_j$ to one of exponent $a_i$, an
endomorphism coefficient is divisible by
$2^{\max(a_i-a_j,0)}$. The image condition
also makes it even. Membership in
$2\operatorname{End}(A)$ requires one more
factor of two beyond the first divisibility
bound. The only possible obstructions are
therefore entries from smaller to larger
cyclic exponents, each contributing at most
one binary choice modulo $2\operatorname{End}(A)$.
The image of $G$ in the unit group of the
quotient ring has size at most
$2^{\sum_{i>j}r_i r_j}$, and its kernel is $G_0$.
This bounds the required density independently
of the magnitudes of the exponent gaps when
the multiplicities are bounded.

### Bounded action exponent gives an elementary action on a power subgroup

Suppose the $P$-action on $A$ has exponent dividing
$2^k$, with $k\ge1$, and its displacements have
image in $2A$. For any action $T=I+U$, the square
has displacement $2U+U^2$, whose image lies in $4A$.
Since $T^2$ has order dividing $2^{k-1}$, the
displacement order equality for image containment
in $4A$ shows that $T^2$ fixes $B=2^{k-1}A$.
The action image on $B$ therefore has exponent
at most two and is elementary abelian, even if
the original action image is nonabelian.

Now let the quartic passing fraction exceed
$3/4$. If the original displacements belong to
$2\operatorname{End}(A)$, their restrictions
belong to $2\operatorname{End}(B)$. The full
mixed-exponent norm theorem applies on $B$.
It follows that each norm image on $A$ is
killed by $2^{k-1}$, since the norm at $2^{k-1}a$
is $2^{k-1}$ times its value at $a$.
In the split model with a quartic shifted
complement this yields the coset power
$s^{2^{k+1}}=1$.

If only the image condition in $2A$ is known,
apply the homocyclic-factor bound on $B$ instead,
assuming the shifted quotient modulo $A$ has
the quartic law. With $d$ distinct cyclic
exponents on nontrivial $B$, the norm image
on $A$ is killed by $2^{k-1}4^{d-1}$.
The gap-weighted bound on $B$ can be used
in place of $4^{d-1}$. When $B=0$ the
factor $2^{k-1}$ already kills the norm.

### A common squared action bounds the norm images

Let $B=2^vA$ and suppose all shifted actions
have the same square $C$ on $B$. For a strict
majority of passing quartics, choose a passing
representative $t$ with zero norm, and put
$L=R_t(I+C)$ on $B$. Every shifted action on
$B$ is $TR_t$ for an action $T$ of $P$. Its
norm is

$$
N(TR_t)=(I+TR_t)(I+C)=(T-I)L.
$$

Let $c=\lfloor\log_2(1/(2\delta-1))\rfloor$,
where $\delta$ is the passing fraction. For
any $b\in B$, the actions with $(T-I)Lb$
zero modulo $B[2^c]$ form the stabilizer
of $Lb$ in that quotient. If the stabilizer
is proper, at least half the shifted coset
has a norm value of order at least
$2^{c+1}$. On each such right coset of $H$,
the passing fraction is at most $2^{-(c+1)}$.
This would give $\delta\le1/2+2^{-(c+2)}$,
contrary to the choice of $c$. Hence every
norm on $B$ has image killed by $2^c$.
On $A$ the corresponding bound is $2^{v+c}$.

In particular, when $J^2$ centralizes the
action on $A$ and the displacements belong to
$I_2$ or $J_2$, a passing fraction above $3/4$
makes all squared actions agree on $2A$ by the
inversion-gap argument. Then $v=1$ and $c=0$,
so all norm images on $A$ are killed by two.
This yields the eighth-power law in the split
model with a quartic shifted complement,
even for a nonabelian action image of unbounded
exponent and a mixed-exponent kernel.

### Twisted products in metabelian extensions have filtered differences

Let $A$ be abelian and normal in $P$, with $P/A$
abelian. Let $\alpha_1,\ldots,\alpha_n$ be
automorphisms preserving $A$, and suppose
$W(x)=\alpha_1(x)\cdots\alpha_n(x)$ takes values
in $A$. For $d\ge1$, if $W=1$ on a fraction
above $1-2^{-d}$, then $W(P)\subseteq\gamma_{d+1}(P)$.
This applies to a shifted power with $j^n=1$
as soon as the abelian quotient satisfies its
full norm law, with no condition on the action
on that quotient.

For a right increment $g$, write $x_i=\alpha_i(x)$,
$g_i=\alpha_i(g)$ and $X_i=x_{i+1}\cdots x_n$.
Moving the fixed factors past the variable ones
gives $W(x)^{-1}W(xg)=\prod_i g_i^{X_i}$, where
$g^h=h^{-1}gh$. This is $W(g)$ times a product
of the commutators $[g_i,X_i]$, each conjugated
by fixed later factors from $g$. They all lie
in the abelian subgroup $P'\le A$. Expanding
$[g_i,X_i]$ in the same way, the first difference
of $W$ is a constant plus a sum of terms
consisting of a variable action operator for
each later $x_j$ applied to a crossed
commutator $[g_i,\alpha_k(x)]$.

A right difference of a variable action operator
inserts a displacement by a fixed element,
which sends $\gamma_i(P)\cap A$ into
$\gamma_{i+1}(P)\cap A$. A right difference of
the crossed commutator is a fixed commutator
plus such a displaced copy of the original
commutator. Along any term, at most one
difference can replace the commutator by a
constant; every other difference inserts an
order in the lower central filtration. More
explicitly, this follows by expanding each
perturbed product and subtracting the original
product, so a new difference must change at
least one of the still-variable factors.
The crossed commutator starts in $\gamma_2(P)$,
so after $d$ further differences all terms lie
in $\gamma_{d+1}(P)$. The map into the abelian
target $A/\gamma_{d+1}(P)$ has vanishing
$(d+1)$-fold differences, giving the conclusion.

### Density trades against commutator exponent in powerful metabelian groups

Let $P$ be a finite powerful metabelian 2-group
with $P'$ of exponent dividing $2^e$. Suppose
$j^4=1$ and the quartic passing fraction in
$Pj$ exceeds $1-2^{-d}$ for $d\ge1$. The quotient
$P/P'$ satisfies the full quartic law at this
density, so the twisted fourth-power map takes
values in the abelian subgroup $P'$. The filtered
difference result puts its image in $\gamma_{d+1}(P)$.

The powerful embedding of each lower central
term gives $\gamma_{i+1}(P)\subseteq\gamma_i(P)^4$.
From $\gamma_2(P)=P'$ onward these are subgroups
of one abelian group, so iteration gives

$$
\gamma_{d+1}(P)\subseteq 2^{2d-2}P'.
$$

Consequently the entire shifted coset satisfies
$s^{2^{2+\max(e-2d+2,\,0)}}=1$.
For example, above three quarters the
fourth-power defect loses at least two powers
of two relative to the exponent of $P'$, and
above seven eighths it loses at least four.
This interpolates between the majority bound
from $P'$ and full quartic vanishing at higher
density, without any condition on the squared
shifting action.

### Powerful nonabelian sections in the lifting series

The same argument also works with a normal series
$N=N_0\ge N_1\ge\cdots\ge N_\ell=1$ in the ambient
group $\langle P,j\rangle$. Suppose the quartic passing
fraction in $Pj$ is greater than $3/4$, and its image
modulo $N$ has exponent dividing $m$. Allow the following
types of section $H/K=N_i/N_{i+1}$:

- An abelian section, with a degree-four descent.
- A powerful 2-group section on which every element of
  $Pj$ acts by an automorphism whose square is inner,
  with a degree-eight descent.
- A section of exponent dividing $e$, with a degree-$e$
  descent by ordinary powering.

The second condition is satisfied, for example, if the
image of the ambient action in $\operatorname{Out}(H/K)$
has exponent dividing two. Refine majority cosets as above
using the threshold $3/4$ at every step. This gives one
passing $t$ with passing fraction greater than $3/4$ in
every $N_i t$. For a powerful section, pass to
$\langle H,t\rangle/K$. The coset $(H/K)(tK)$ still has
passing fraction greater than $3/4$ by equal fibre sizes,
and $(tK)^4=1$. The inner-square theorem applies to this
section and gives $(ht)^8\in K$ for all $h\in H$.
For an abelian section, $(ht)^4\in K$ by the norm argument.
For a bounded-exponent section, $h^e\in K$ directly.

Starting with $(xt)^m$ and composing these descents gives
a single positive equation on $P$. If there are $a$
abelian sections and $b$ powerful sections, the degree
is $m4^a8^b$ times the product of the chosen exponents
of the bounded-exponent sections. This allows sections
of unbounded exponent with nonabelian multiplication
whenever their outer action has the stated square property.

### A shifted fibre of exactly three quarters needs the eighth power

The strict density hypothesis cannot be replaced by
a weak one if the goal is to make the original
fourth-power fibre full. This already fails with
a coefficient inducing exact order four and
having an inner square.

Take P=C₁₆⋊C₄ with generators a,c and c a c⁻¹=a¹³.
Then P′=⟨a⁴⟩⊆P⁴ and P has class two. Adjoin an
involution j₀ that inverts a and fixes c, which
defines an automorphism since these actions
respect the semidirect relation. Set j=cj₀.
It has order four, and its squared action is
conjugation by c², which acts nontrivially
on a. Thus its action has exact order four.
The cosets Pj and Pj₀ agree.

On s=a^u c^v j₀, direct collection gives

    s² = a^(u(1−13^v)) c^(2v),
    s⁴ = a^(u(1−13^v)(1+13^(2v))) = a^(8uv).

The exponent in the last expression is read
modulo 16. The fourth power fails precisely
when u and v are both odd, and every eighth
power is one. Exact enumeration confirmed the
48 passes and 16 failures among 64 elements
of the shifted coset. This establishes
sharpness at the endpoint in class two and
shows that the eighth power may be necessary
there. It leaves the interval (3/4,7/8] for
an inner-square class-three fourth-power
fibre unresolved.

### The norm on the defect subgroup improves the density bound

Let $P$ be a finite metabelian 2-group, let $j^4=1$
normalize $P$, and let $d\ge1$. Suppose the passing
fraction of the shifted fourth-power word exceeds
$1-2^{-d}$. Then

$$
(xj)^{16}\in\gamma_{2d+1}(P)\qquad(x\in P).
$$

Indeed the abelian quotient norm vanishes by majority,
and the filtered difference argument above puts every
defect in $A=\gamma_{d+1}(P)$. This is an abelian normal
subgroup preserved by $\theta=\operatorname{Ad}(j)$.
Write its group law additively. On the fibre $Axj$,
the fourth powers have the form
$N_x(a)+(xj)^4$, where $N_x=1+T_x+T_x^2+T_x^3$
and $T_x=\operatorname{Ad}(xj)|_A$. Each nonzero $N_x$
has a kernel of index at least two, so its fibre is at
most half passing. The fraction of $x\in P$ with
$N_x=0$ therefore exceeds $1-2^{-(d-1)}$.

Let $F_i=[A,{}_iP]$, so that the action differences
$R_u-1$, with $R_u=\operatorname{Ad}(u)|_A$, send
$F_i$ into $F_{i+1}$. On $A$, the $R_u$ commute
because $P'$ centralizes $A$. For each $k$,
write $T_x^k=S_k(x)\theta^k$, where
$S_k(x)=\prod_{i=0}^{k-1}R_{\theta^i(x)}$ is a
homomorphism in $x$ by that commutativity. Each
$S_k(u)-1$ also sends $F_i$ into $F_{i+1}$. The
$d$-fold right difference of $S_k(x)\theta^k$ is
therefore a product of $d$ such displacements, followed
by the fixed filtration-preserving action $\theta^k$ and
an action preserving the filtration. Its image lies
in $F_d$. Consequently the map $x\mapsto N_x$ into
$\operatorname{Hom}(A,A/F_d)$ has vanishing $d$-fold
differences. The degree-$(d-1)$ support bound and the
strict density force it to be identically zero.

Now $w=(xj)^4\in A$ is fixed by $T_x$. Thus
$4w=N_x(w)\in F_d=\gamma_{2d+1}(P)$, as claimed.
If $P$ is powerful and $P'$ has exponent at most
$2^e$, this gives exponent at most
$2^{4+\max(e-4d+2,0)}$ on the shifted coset. One can
take the smaller of this and the earlier bound
$2^{2+\max(e-2d+2,0)}$.

The same norm argument applies with $A$ replaced
by any $\gamma_m(P)$ for $m\ge2$. The fibre bound
uses only the kernel size when the norm is nonzero.
It holds whether the fourth-power offset is inside
or outside the subgroup. Thus induction starting
with the filtered fourth-power bound gives

$$
(xj)^{4^t}\in\gamma_{td+1}(P)\qquad(t\ge1).
$$

For powerful $P$, minimizing
$2t+\max(e-2td+2,0)$ over positive $t$ bounds the
binary logarithm of the coset exponent. For example,
when $e=10$ and the passing fraction exceeds $3/4$,
the choices $t=1,2,3$ give respective exponent
bounds $1024,256,64$.

### Dense twisted-word fibres are constant along abelian layers modulo commutators

Let $P$ be any finite group, $A$ an abelian normal
subgroup, and $\alpha_1,\ldots,\alpha_n$ endomorphisms
of $P$ preserving $A$. Put $W(x)=\prod_i\alpha_i(x)$
and $F_i=[A,{}_iP]$, starting with $F_0=A$.
If a fibre of $W$ has density above $1-2^{-d}$ for
$d\ge1$, then

$$
W(ax)W(x)^{-1}\in F_d\qquad(a\in A,\ x\in P).
$$

For fixed $x$, collect $W(ax)W(x)^{-1}$ in $A$.
The resulting map of $a$ is the homomorphism

$$
L_x=\sum_{k=1}^n R_{\alpha_1(x)\cdots\alpha_{k-1}(x)}
                       \alpha_k|_A,
\qquad R_z=\operatorname{Ad}(z)|_A.
$$

On a coset where $L_x$ is nonzero, a prescribed
word value occurs at most half the time, because
each nonempty fibre of $L_x$ is a translate of
its proper kernel. Thus $L_x=0$ on a fraction
greater than $1-2^{-(d-1)}$ of $P$.

Take right differences of the displayed formula
for $L_x$, writing each prefix action as an
ordered product of its individual conjugation
operators. Replacing $x$ by $xu$ replaces
$R_{\alpha_i(x)}$ by
$R_{\alpha_i(x)}(1+(R_{\alpha_i(u)}-1))$.
Subtracting the original expression inserts at
least one new displacement into each surviving
term. On iteration, the fixed inserted factors
stay in place, while each difference inserts at
least one more. All conjugations preserve the
filtration and each displacement advances it
by one. Thus $d$ differences annihilate
$x\mapsto L_x$ as a map to
$\operatorname{Hom}(A,A/F_d)$. The support bound
forces this map to be identically zero at the
stated density. Commutativity of the action
image is unnecessary.

In particular, if $[A,{}_dP]=1$ then the
entire fibre is a union of $A$-cosets. Its density
is the fraction of those cosets where the induced
map $P/A	o P$ takes the prescribed value.
For metabelian $P$ and $A=P'$, the fourth-power
defect in $\gamma_{d+1}(P)/\gamma_{d+2}(P)$
already factors through $P/P'$ at density above
$1-2^{-d}$. This applies to the actual defect
value, even when the projected word only gives
the trivial value on $P/P'$.

### Twisted conjugacy sharpens the quartic gap when the coinvariants are small

Let $P$ be finite, let $j^4=1$ normalize $P$, and let
$A$ be a $j$-invariant abelian normal subgroup with
$B=P/A$ abelian. Write $\theta=\operatorname{Ad}(j)$
and $C=B/(1-\theta)B$. If the passing fraction in
$Pj$ exceeds $1-1/(2|C|)$, then the whole coset
satisfies the quartic law.

For each $b\in B$ take a lift $x\in P$ and put
$s=xj$. The fraction of passing elements in $As$
is either zero or $1/|\operatorname{im}N_s|$,
where $N_s=1+T_s+T_s^2+T_s^3$ on $A$ and
$T_s=\operatorname{Ad}(s)|_A$. Indeed, the
fourth powers are $N_s(a)s^4$ in multiplicative
notation on the coset $As^4$. Thus every non-full
fibre has passing fraction at most one half.

Conjugation by $g\in P$ sends the $A$-coset
labelled by $b$ bijectively to the one labelled
by $b+(1-\theta)\bar g$, preserving the identity
of the fourth power. Hence all the equal-sized
fibres over a class in $C$ have the same passing
fraction. Each non-full class contributes at least
$1/(2|C|)$ to the exceptional fraction, proving
the gap. The same calculation works for any
shifted $n$-th power, with the $n$-term norm.

For example, the bound is sharp at $|C|=2$ even
for an ordinary fourth power. Take the dihedral
group of order sixteen, let $A$ be its rotations,
and let $j=1$. All eight reflections pass, while
exactly four rotations pass. Thus the density is
$3/4$ and the law is not full.

At any density above one half the abelian quotient
already satisfies the full quartic law, so
$1+\theta+\theta^2+\theta^3=0$ on $B$ and $4C=0$.
In particular, if $P$ is a 2-group and the
coinvariants of $P/A$ modulo two have dimension
$r$, then $|C|\le4^r$. The bound for $r=1$ is
therefore at most $7/8$, regardless of the class
or exponent of $P$ and without an inner-square
assumption on the shifting action.

There is also a factorization of the first
potentially nonzero lower-central defect. In
the metabelian case take $A=P'$, and assume a
passing density above $1-2^{-d}$. The previous
factorization makes the fourth-power defect
in $\gamma_{d+1}(P)/\gamma_{d+2}(P)$ constant
on each $A$-coset. Conjugation by $P$ acts
trivially on that layer, so the defect factors
through $C$, and is fixed by $\theta$ because
each fourth power commutes with its base. In
particular, if $|C|\le2^d$ the strict density
forces that layer to vanish as well, even in
the range where the full-fibre gap above does
not apply.
Under this size condition the iterated norm
descent on commutator layers consequently starts
one step deeper, giving
$(xj)^{4^t}\in\gamma_{td+2}(P)$ for each $t\ge1$.

### Cyclic coinvariants of order four confine the exceptional norm

Keep the abelian normal subgroup $A$ and abelian
quotient $B$ of the twisted-conjugacy argument.
Suppose $C=B/(1-\theta)B$ is cyclic of order four
and the quartic passing fraction exceeds $3/4$.
Every coinvariant class contains a passing
element, because a wholly failing class would
cost $1/4$. The norm can be nonzero in at most
one class, since each nonzero class costs at
least $1/8$.

Choose $u\in P$ mapping to a generator of $C$
and let $N_k$ be the norm on $A$ of $u^k j$.
Every fibre in the same class as $Au^k j$
is conjugate to it, and vanishing of the norm
is invariant under that conjugation. Write
$J=\theta|_A$ and $N_k=\sum_{i=0}^3 S_i^k J^i$,
where $S_i=\prod_{h=0}^{i-1}R_{\theta^h(u)}$.
This uses the commutativity of the $P$-actions
on $A$, which follows from $P/A$ abelian.
If there is an exceptional class, take any
$k$ in it. The next three norms vanish, so
the third forward difference at $k$ equals
$-N_k$. Its terms are
$(S_i-1)^3 S_i^k J^i$, whose images are in
$[A,{}_3P]$. Each fibre has a passing element,
so its fourth powers lie in the image of its
norm. We conclude that every fourth power
in $Pj$ belongs to $[A,{}_3P]$. For $A=P'$
this gives $\gamma_5(P)$ without a powerfulness
assumption.

There is an additional exponent bound when
$R_x-1\in4\operatorname{End}(A)$ for every
$x\in P$. This condition holds, for example,
if $P$ is powerful and $A=P'$ is homocyclic,
by powerful embedding. The commuting $S_i$
give a linear recurrence on the norms, with
characteristic polynomial $\prod_{i=0}^3(X-S_i)$:
each term $S_i^k J^i$ satisfies the recurrence
with its coefficients acting on the left.
Apply the recurrence with indices $k-2$ through
$k+2$. Only the central norm $N_k$ can be
nonzero, so $e_2(S_0,S_1,S_2,S_3)N_k=0$.
Here $e_2=6I+4E=2(3I+2E)$ for an endomorphism
$E$. The factor $3I+2E$ is invertible on a
finite abelian 2-group, by the finite geometric
series after dividing by three. Thus the
exceptional norm is killed by two, and every
element of $Pj$ has eighth power one.

Under the same divisibility condition the
third difference also puts the norm image in
$64A$. In particular the fourth-power law is
full if the exponent of $A$ divides $64$.

The quartic law is also full at this density
if the action on $A$ factors through $C$.
Indeed $R_u^4=I$. Put $D=R_u-I=4V$ and expand

$$
0=(I+D)^4-I=4D(I+6V+16V^2+16V^3).
$$

The last factor is invertible on a finite
abelian 2-group, so $4D=0$. Each $S_i$
is now a power of $R_u$, hence $S_i-I$ is
a multiple of $D$ in the endomorphism ring.
Since $D^2=4DV=0$, the third difference
vanishes, proving the full law. The
factorization through $C$ holds whenever
$J$ centralizes the action image of $P$ on
$A$, including when $\theta$ acts trivially
on $P/A$.

### An involutory paired action rules out the exceptional class

In the cyclic order-four setting above, keep the
divisibility by four of the action differences.
For a lift $u$ of a generator of $C$, put
$R=R_u$, $S=R(JRJ^{-1})$ and $T_k=R^kJ$ on $A$.
The full quartic law on the abelian quotient
gives $T_k^4=I$. If $S^2=I$, the passing density
above $3/4$ already implies the full quartic law.

Write $S=I+4V$. The equation $S^2=I$ gives
$2(S-I)(I+2V)=0$, so $S-I$ has image killed by
two. Also $T_k^2=S^kJ^2$. Therefore
$W_k=I+T_k^2$ depends only on the parity of $k$,
and the difference between its two values is
$(S-I)J^2$, with image killed by two.

For the norm $N_k=(I+T_k)W_k$ we now have

$$
N_{k+2}-N_k=(R^2-I)T_kW_k.
$$

At least one parity has both norms zero, since
there is at most one exceptional residue modulo
four. For that parity the equation gives
$(R^2-I)W_k=0$: $T_k$ commutes with $W_k$ and
is invertible. But $R^2-I$ is divisible by four
and therefore kills the image of the difference
between the two $W_k$ values. Thus
$(R^2-I)W_k=0$ at the other parity as well.
The norms are two-periodic, which excludes a
single exceptional residue. As every fibre has
a passing element, all fourth powers are one.

In particular the extra hypothesis holds when
$J^2$ centralizes the action image of $P$ on
$A$. Then $S$ commutes with $J^2$ and
$T_1^4=(S J^2)^2=S^2$. This includes shifts
which permute the image by a nontrivial
involution. For the unresolved case, a
generator lift must have a paired action
whose square is nontrivial.

For the remaining case only one orbit of action
generators is needed. The $\theta$-stable subgroup
of $B$ generated by the orbit of $\bar u$ surjects
onto $C$. On the quotient by that subgroup,
$1-\theta$ would be surjective. It is nilpotent
on any finite abelian 2-group with $\theta^4=1$,
since $(1-\theta)^4$ is zero modulo two.
The quotient is therefore zero. Thus the
action image on $A$ is generated by the four
conjugates of $R$ under $J$. Their product
is the identity by the full quartic law on
$B$. An exceptional example must satisfy
these two constraints as well as $S^2\ne I$.

### A lift by two binary digits removes an exceptional norm

In the cyclic order-four setting with divisible
action differences, suppose the abelian layer
$A$ is a free module over $\mathbb Z/2^e\mathbb Z$.
If there is a nonzero shifted norm, the
corresponding order-four operator on $A$ cannot
lift to an operator of order dividing four over
$\mathbb Z/2^{e+2}\mathbb Z$ of the same rank.

Indeed, the preceding depth bound makes the
norm zero for $e\le6$. Otherwise suppose $T$
has such a lift $\widetilde T$. Its lifted norm
$\widetilde N=1+\widetilde T+\widetilde T^2+
\widetilde T^3$ is divisible by eight because
the original norm has image in $64A$.
Writing $\widetilde N=8U$, the order-four
identity gives

$$
0=\widetilde N^2-4\widetilde N
  =4(2U-I)\widetilde N.
$$

The matrix $2U-I$ is invertible modulo
$2^{e+2}$. Thus $4\widetilde N=0$ there
and its reduction modulo $2^e$ is zero.

In particular the full quartic law follows
if the shift and its action orbit lift to
a finite-rank free $\mathbb Z_2$-module
with the four lifted actions commuting,
their product equal to the identity, and
the lifted shift having fourth power one.
These conditions ensure that every lifted
shifted operator has fourth power one.
This also works for a quotient by a lattice
inside $8L$ preserved by the lifts, where
$L$ is the free $\mathbb Z_2$-module:
each lifted norm maps $L$ into $8L$ and
the same identity gives zero directly
by torsion-freeness.

The constraints on one operator alone do allow
a nonzero norm. For $e\ge7$, on $\mathbb Z/2^e\mathbb Z$
take $T=-1+2^{e-2}$. Its fourth power is one and
its norm is $2^{e-1}$, which is killed by two
and lies in $64A$. For any integer lift of this
scalar, the fourth power minus one has binary
valuation exactly $e$: in the expansion about
$-1$, the linear term has valuation $e$ and all
higher terms have greater valuation. Thus it
fails to lift even one binary digit. This
example concerns just the exceptional operator.
The remaining issue is to fit it or an
analogous operator into an action orbit with
three vanishing norms.

### The full quartic gap for cyclic coinvariants and divisible actions

In the cyclic order-four setting, assume the
$P$-action displacements on $A$ are divisible by
four as endomorphisms. A passing density above
$3/4$ forces the full quartic law, even with
mixed cyclic orders and a paired action whose
square is nontrivial. The proof compares
fourth-power defects of arbitrary lifts.

Enlarge each cyclic factor of $A$ by two
binary digits to obtain $A^+$. Its quotient
by $A^+[4]$ is $A$. The map
$operatorname{End}(A^+)	ooperatorname{End}(A)$
is surjective. A matrix entry from a cyclic
factor of order $2^a$ to one of order $2^b$
must be divisible by $2^{max(b-a,0)}$,
which is the same condition before and after
adding two digits to both factors. Invertible
matrices lift to automorphisms because their
lifts are invertible modulo two. Write $K$
for the kernel in the endomorphism ring.
It consists of the operators killed by four,
so $K$ annihilates $4operatorname{End}(A^+)$
on either side.

Lift $R=R_u$ and $J$ to automorphisms
$widehat R,widehat J$ of $A^+$, taking
$widehat R-I$ divisible by four. Put
$widehat R_i=widehat J^iwidehat Rwidehat J^{-i}$
for $0le i<4$ and $widehat T_k=widehat R^kwidehat J$.
The commutators of the $widehat R_i$ belong to
$I+K$ because their reductions commute. They
centralize the $widehat R_i$, which differ
from $I$ by multiples of four. The product
$U=widehat R_0widehat R_1widehat R_2widehat R_3$
and $widehat J^4$ belong to $I+K$, by the
quartic law on $B$ and the order of $J$.

Collecting powers gives
$prod_iwidehat R_i^k=U^k V^{inom{k}{2}}$
for a fixed product $V$ of commutators in
$I+K$. Here the order of the four factors
is the same in both products; the case $k=2$
fixes the sign convention for $V$. Both
$U-I$ and $V-I$ are multiples of four as well,
so each annihilates $K$ on either side.
Multiplying the collected product by
$widehat J^4$ shows that
$E(k)=widehat T_k^4-I$ is an additive
endomorphism-valued polynomial in $k$ of
binomial degree at most two.

Let $widehat N_k$ be the four-term norm of
$widehat T_k$ and let $Q(X)=X^2+2X+3$.
The scalar polynomial identity evaluated on
$widehat T_k$ gives

$$
widehat N_k^2-4widehat N_k
  =E(k)Q(widehat T_k)=E(k)Q(widehat J).
$$

The last equality holds because $E(k)in K$
and $widehat T_k-widehat J$ is divisible
by four. The third-difference argument above
puts every reduced norm $N_k$ in
$64operatorname{End}(A)$: on the exceptional
class it is the signed third difference of
the three zero norms and itself, and every
term of the difference has three factors
divisible by four. Lift this divisibility
to write $widehat N_k=64H_k+Z_k$ with
$Z_kin K$. The left side becomes

$$
4(16H_k-I)widehat N_k+Z_kwidehat N_k.
$$

The factor $16H_k-I$ is invertible.
Moreover $Z_kwidehat N_k=Z_0widehat N_0$,
since both $widehat N_k-widehat N_0$ and
$Z_k-Z_0$ are divisible by four while each
$Z_k$ belongs to $K$. Thus $N_k=0$ is
equivalent to
$E(k)Q(widehat J)-Z_0widehat N_0=0$:
the latter says $4widehat N_k=0$, exactly
the condition that $widehat N_k$ belongs to $K$.

If one coinvariant residue is exceptional,
the three consecutive indices after it have
zero norm. The quadratic binomial polynomial
$E(k)Q(widehat J)-Z_0widehat N_0$ has zero
third difference. Its three consecutive zero
values force the preceding value to be zero
as well. Hence every norm vanishes. Each
fibre has a passing element, so every fourth
power is one.

In particular, this proves the full law above
$3/4$ for a powerful metabelian 2-group whose
commutator subgroup is homocyclic and whose
abelianization coinvariants under the shift
are cyclic. Powerful embedding supplies
endomorphism divisibility on a homocyclic
commutator subgroup. Coinvariants of order
one or two were already covered by the
twisted-conjugacy bound. Order four is the
largest possible cyclic order at majority
density.

### A mixed-exponent power bound from image containment alone

Keep cyclic order-four coinvariants and passing
density above $3/4$, but assume only that each
action displacement sends $A$ into $4A$.
The earlier third difference puts every norm
image in $64A$. If $2^a$ is the smallest cyclic
order of $A$, then $A/2^a A$ is homocyclic.
The induced action displacements on this
quotient are divisible by four as endomorphisms.
Project the passing set to $P/2^a A$; its
density can only increase. The cyclic-coinvariant
proof therefore kills the induced norms there. Hence the original
norms have image in $B_0=2^{\max(a,6)}A$.

Use the recurrence with characteristic polynomial
$\prod_{i=0}^3(X-S_i)$. If one residue has
nonzero norm, the two preceding and two
following indices have zero norm. For every
norm value $y\in B_0$ it follows that

$$
(6I+F)y=0,qquad F(B_0)\subseteq 4B_0,
$$

since each $S_i$ acts as the identity modulo
four times $B_0$. Let $W$ be the maximum
number of gaps of size at least two in a
strictly increasing chain of cyclic exponents
of $B_0$; a gap of size one contributes zero.
Then $2^{1+W}y=0$. In particular, if $A$
has only two distinct cyclic orders, either
$B_0=0$ or $B_0$ is homocyclic. In this case
every element of the shifted coset has eighth
power one. In general its exponent divides
$2^{3+W}$, since each fourth power belongs
to a norm image.

For the linear bound, lift $F$ to an integer
matrix with entry in row $i$, column $j$
divisible by $2^{\max(2,b_i-b_j)}$, where
$b_i$ are the cyclic exponents of $B_0$.
Then $F=2G$ in this matrix representation,
with $G$ even. The equation for representatives
of $y$ becomes $(3I+G)y=z$ where $z_i$ is
divisible by $2^{b_i-1}$. Invert $3I+G$
by its finite geometric sum modulo the
largest cyclic order. An entry along a step
$u=b_i-b_j$ contributes valuation at least
$\max(1,u-1)=u-\min(u-1,1)$. Thus each
term of the sum has valuation in coordinate
$i$ at least $b_i-1$ minus the total weight
of its chain of steps, with step weight
$\min(u-1,1)$. Delete zero steps and combine
opposite-sign steps, using
$\min(u-1,1)+\min(v-1,1)\le\min(u+v-1,1)$
when $uv<0$. These changes do not decrease
weight. A decreasing chain has negative
weight, and an increasing chain has weight
at most $W$. This proves the claimed bound.

The lift argument needs more care under
image containment. For example take
$A=C_2\oplus C_8$ and its two-digit lift
$A^+=C_8\oplus C_{32}$. On $A^+$ let $D$
send the first generator to four times the
second one and the second to zero. It has
image in $4A^+$. If $Z$ sends the first
generator to twice itself and the second to
zero, then $Z\in K$ but $DZ\ne0$.
In general $KD=0$ for image-contained
displacements, whereas $DK$ can transfer
kernel values to strictly longer cyclic
factors. This is the obstruction to using
the same quadratic collection argument.

### Paired involutions with image containment

The paired-involution case gives the full
quartic law under image containment for
arbitrary mixed cyclic orders. Keep cyclic
order-four coinvariants and density above
$3/4$, and assume each action displacement
has image in $4A$. For a generator lift $u$
put $R=R_u$, $D=R-I$, and $S=R(JRJ^{-1})$
as before. Suppose $S^2=I$.

Write $L=S-I$. It has $L(A)\subseteq4A$.
The identity $2L=-L^2$ gives $2L(A)\subseteq
4L(A)$, so $2L(A)=0$ by finiteness. Since
the $P$-actions on $A$ commute, $D$ and $L$
commute. Hence $DL=LD=0$: $D(A)\subseteq4A$
and $L$ kills $2A$.

As before $W_k=I+(R^kJ)^2$ is constant on
each parity. The difference between the two
values is $LJ^2$ up to sign. The identity

$$
N_{k+2}-N_k=(R^2-I)(R^kJ)W_k
$$

holds without divisibility as endomorphisms.
One parity has both norms zero, so
$(R^2-I)W_k=0$ on that parity, using that
$R^kJ$ commutes with $W_k$. The same
vanishing holds on the other parity,
because $R^2-I=(2I+D)D$ annihilates $L$.
Thus the norms are two-periodic, which
excludes a single exceptional residue.
All fibres have a passing element and
all norms are zero, so the quartic law
holds on the entire shifted coset.

In particular this covers $J^2$ centralizing
the action image on $A$, including when
$J$ permutes it by a nontrivial involution.
For powerful metabelian $P$ and $A=P'$,
powerful embedding supplies the required
image containment irrespective of the cyclic
orders of $A$.

### Twisted conjugacy makes every exceptional norm involutory

Under image containment alone the eighth-power
bound in fact holds for arbitrary mixed cyclic
orders when the coinvariants are cyclic of
order four and the passing density exceeds
$3/4$. The characteristic recurrence and
the conjugation between representatives four
indices apart give two expressions for the
same norm.

Use $S_i=\prod_{h<i}R_{\theta^h(u)}$ as
before, and put $M=\prod_{i=0}^3 S_i$.
If $k$ is in the exceptional class, the
three intermediate norms vanish. The
recurrence on $k$ through $k+4$ gives
$N_{k+4}=-M N_k$. On the other hand, in
$B=P/A$ define
$\bar g=3\bar u+2\theta(\bar u)+\theta^2(\bar u)$.
The quotient quartic law gives
$(1-\theta)\bar g=4\bar u$. Thus conjugation
by a lift $g$ carries the fibre of $u^k j$
to the fibre of $u^{k+4}j$. The action of
$g$ on $A$ is precisely
$M=R_u^3 R_{\theta(u)}^2 R_{\theta^2(u)}$.
Elements within an $A$-fibre induce the
same action on $A$, so
$N_{k+4}=M N_k M^{-1}$.

Comparing the expressions yields
$N_k M=-N_k$ and hence
$2N_k=-N_k(M-I)$. Since $(M-I)A\subseteq4A$,
we obtain $2N_k(A)\subseteq4N_k(A)$.
This forces $2N_k(A)=0$ in a finite
abelian 2-group. Thus the image of every
norm is killed by two, and each fourth
power lies in such an image because all
fibres have passing elements. Every element
of the shifted coset has eighth power one.
This includes the powerful metabelian case
with cyclic coinvariants without any
restriction on the commutator exponent.

The same comparison applies to a shifted
$n$-th power for even $n$ when $A$ is a finite
abelian 2-group, $j^n=1$, the coinvariants
$B/(1-\theta)B$ are cyclic of order exactly
$n$, and the passing density exceeds $1-1/n$.
Every coinvariant class then has a passing
element and at most one has a nonzero norm.
Use the $n$ prefix actions in the characteristic
polynomial, and take
$\bar g=\sum_{i=0}^{n-2}(n-1-i)\theta^i(\bar u)$.
The quotient norm gives $(1-\theta)\bar g=n\bar u$,
and the action of $g$ is the product of those
prefix actions. The even degree of the recurrence
again gives the minus sign between consecutive
exceptional indices, so the same image-containment
argument gives the full equation $s^{2n}=1$.

### The action on a hypothetical exceptional norm image

In the cyclic order-four setting with image
containment, suppose the remaining exceptional
norm is nonzero. Recenter the shift at a
passing element in its class, so that the
exceptional norm is $N=N_0$ and $J$ is the
action of that passing element. Let $W$ be
the subgroup generated by the translates
of $N(A)$ under the actions of $P$. It lies
in $A[2]\cap64A$. It is $J$-invariant,
and $J$ fixes each element of $N(A)$.

Write $e_i$ for the elementary symmetric
polynomials in the four commuting prefix
actions $S_0,S_1,S_2,S_3$. Centering the
recurrence in turn at each of the three
interior positions of a window containing
$N_0$ gives $e_1N=e_2N=e_3N=0$. Each
$e_i$ commutes with the $P$-actions, so
these three endomorphisms kill $W$.
Here $W$ has characteristic two and
$S_0=I$. Put $X=S_1-I$ and $Y=S_2-I$
on $W$. The three relations give

$$
S_3-I=X+Y,qquad
X^2+XY+Y^2=0,qquad
X^2Y+XY^2=0.
$$

In particular each of $X,Y,X+Y$ has cube
zero. Put $R_i=R_{\theta^i(u)}$. Conjugation
by $J$ cyclically permutes the four $R_i$,
and on $W$ they have the expressions

$$
R_0=I+X,\quad
R_1=(I+X)^{-1}(I+Y),\quad
R_2=(I+Y)^{-1}(I+X+Y),\quad
R_3=(I+X+Y)^{-1}.
$$

For $v\in N(A)$, one has $Jv=v$, so
$N(Xv)=\sum_{i=0}^3(R_i-I)v$. On $W$,
expanding the inverses by the terminating
geometric series gives
$\sum_i(R_i-I)=Y^2$. The linear terms
cancel, the quadratic terms sum to $Y^2$,
and the cubic terms vanish by the two
relations above. But $Xv\in W\subseteq2A$
and $N$ kills $2A$, so $Y^2v=0$. By
commutativity this holds throughout $W$.

Thus on the submodule generated by any
$v\in N(A)$ the action algebra is a
quotient of the four-dimensional algebra

$$
\mathbb F_2[X,Y]/(Y^2,\ X^2+XY).
$$

In particular all products of three action
displacements vanish on $W$, and the
paired action $S_2$ is involutory there.
This confines any exceptional norm to a
layer with a short action filtration, even
if the paired action is not involutory on
the original abelian layer.

### A mixed-order example attains density seven eighths

Image containment by itself permits an exceptional
class. The following finite powerful metabelian
2-group has a shifted quartic passing density of
exactly $7/8$, with an element of order eight in
the shifted coset. Its abelian normal subgroup
$A$ has $(R-I)A\subseteq4A$ for the actions of $P$,
and the shift coinvariants of $P/A$ are cyclic of
order four. Thus the general full-law threshold
$7/8$ from twisted conjugacy is sharp under image
containment.

Work in the finite commutative ring
$S=(\mathbb Z/128\mathbb Z)[x,y,z]/(x,y,z)^4$.
Set $r_0=1+4x$, $r_1=1+4y$, $r_2=1+4z$,
and $r_3=(r_0r_1r_2)^{-1}$. The automorphism
$\sigma$ sending $x$ to $y$, $y$ to $z$ and
$z$ to $(r_3-1)/4$ cycles the four $r_i$.
The divided expression here is formed in
integral formal power series before reducing
modulo 128 and truncating. In the formal ring
the product of the four $r_i$ is one, so
cyclic substitution indeed has fourth power
one. Put $\mathcal R=S[J;\sigma]/(J^4-1)$,
where $Js=\sigma(s)J$.

Let $\Gamma$ act on the additive group of
$\mathcal R$ by left multiplication, generated
by $r_0,r_1,r_2,J$. Its integral span consists
of the span of $4^{a+b+c}x^a y^b z^c J^i$
for $a+b+c\le3$ and $0\le i<4$.
In one direction, each such monomial is a
product of the differences $r_i-1$ and a
power of $J$. In the other direction, the
weighted polynomial span is preserved by
$\sigma$, contains the $r_i$ and their
geometric-series inverses, and is closed
under multiplication.

Use the linear functional $\ell$ on
$\mathcal R$ given by the four coefficient
rows in [the exact verifier](check_mixed_quartic.py).
Let $H$ be the common kernel of the
functionals $v\mapsto\ell(\gamma v)$ for
$\gamma\in\Gamma$, and let $A=\mathcal R/H$
additively. The kernel is stable under
$\Gamma$. The verifier identifies classes
in $A$ by their tuples of pairings with
the 80 weighted basis multipliers above.
For each $k=0,1,2,3$ it evaluates the norm
of $r_0^kJ$ on all 80 additive basis
elements of $\mathcal R$. The resulting
pairing tuples have image orders $2,1,1,1$
respectively: for $k=0$ the two tuples
are zero and a nonzero tuple with entries
zero or 64, and for the other three only
the zero tuple occurs. This verifies the
norm images directly, without relying on
a normal-form algorithm for $H$.

Take the additive group
$B=(\mathbb Z/32\mathbb Z)[t]/(1+t+t^2+t^3)$
and let $t^i$ act on $A$ as left
multiplication by $r_i$. This is an action
because the $r_i$ commute, their product is
one and their orders divide 32, as checked
by the verifier. On $P=A\rtimes B$, adjoin
a shift of order four acting as $J$ on $A$
and as multiplication by $t$ on $B$.
The coinciding rotations of the actions
make this an automorphism. The commutator
subgroup of $P$ lies in $4A\subseteq P^4$,
so $P$ is powerful, and $P$ is metabelian
because both $A$ and $B$ are abelian.

The shift coinvariants of $B$ are obtained
by putting $t=1$, giving $C_4$. Each
representative $kt^0$ of a coinvariant
class gives a passing element in the
split coset, since $1+t+t^2+t^3=0$ in
$B$. Its passing fraction on the $A$-fibre
is the reciprocal of the norm image
order. Averaging over the four equally
large classes gives $(1/2+1+1+1)/4=7/8$.
The nonzero norm supplies a fourth power
of order two and hence an element of order
eight in the shifted coset. The cyclic
coinvariant condition here concerns the
quotient by $A$.

### Cyclic coinvariants of the actual abelianization constrain the commutator module

Let $P$ be a finite powerful metabelian 2-group.
Take $A=P'$ and assume the coinvariants of
$B=P/P'$ under $\theta$ are cyclic of order four.
Suppose the shifted quartic density exceeds
$3/4$ and there is a nonzero norm. Then the
density is exactly $7/8$, and the commutator
subgroup is generated additively by the
shift orbit of one basic commutator. In
particular $A$ has rank at most three.

Recenter at a passing element of the
exceptional class, so that its norm is
$N=N_0$. Choose $u$ mapping to a generator
of the coinvariants and write $u_i=\theta^i(u)$.
Their images generate $B$: on the quotient
by their span, $1-\theta$ would be both
surjective and nilpotent. The Frattini
quotient of $P$ is a quotient of $B$, so
the $u_i$ generate $P$. The class of $u$
is full, since its norm is zero and
each class contains a passing element.
Thus $u_0u_1u_2u_3=1$ in $P$, and the
first three $u_i$ already generate $P$.

Write $c_0=[u_0,u_1]$, $c_1=[u_1,u_2]$,
and $o=[u_0,u_2]$. Their images generate
$V=A/2A$, since commutators of generators
normally generate $P'$ and conjugation
is trivial on $V$. On $V$ the commutator
is bilinear: powerful embedding gives
$[A,P]\subseteq4A$, so $P/2A$ has class
at most two. The relation for $u_3$
therefore gives, in additive notation,

$$
Jc_0=c_1,\qquad Jc_1=c_1+o,\qquad Jo=c_0+c_1.
$$

It follows that $V$ is generated by
$c_0,Jc_0,J^2c_0$. Lifting those generators
gives the same conclusion for $A$, since
a proper subgroup of a finite abelian
2-group cannot generate modulo two.

Now $N(A)$ is killed by two, and
$NJ=N$. Thus it is generated by the
single element $N(c_0)$. Under the
nonzero hypothesis it has order two.
All fibres in the exceptional class
have passing fraction one half, and
the other three classes are full.
The density is consequently $7/8$.
An example attaining that density with
the actual abelianization condition
must realize this cyclic commutator
module in a group generated by three
consecutive members of one shift orbit.

### A single orbit subgroup of a split model loses a partial defect

Suppose $P=A
times B$ and the shift
preserves the splitting, as in the
verified example. Assume the cyclic
order-four hypotheses with image
containment and passing density above
$3/4$. For any $u$ projecting to a
generator of the coinvariants, let
$Q=langle u,	heta(u),	heta^2(u),	heta^3(u)
angle$.
Then the density on $Qj$ is either
$3/4$ or one. In the verified example
it is always one, because the exceptional
class is the class containing $j$.

The image of $Q$ in $B$ is all of $B$,
by nilpotence of $1-	heta$ on the finite
abelian 2-group quotient by the orbit.
Write $u=(a,b)$ in the split model. The
$P$-action on $A/2A$ is trivial, so a word
in the orbit generators with total
exponents $m_i$ has abelian-layer
coordinate $sum_i m_i J^i a$ modulo
$2A$. If the word belongs to $A$, its
projection to the coinvariants of $B$
gives $sum_i m_i=0$ modulo four.

For a representative of the exceptional
class take $u^k j$ and write $N_k$ for its
norm on $A$. It is killed by two, and
$N_kR_b^k=N_k$ because $(R_b^k-I)A$
lies in $4A$. Since $N_k$ commutes with
$R_b^kJ$ and $(R_b^kJ)N_k=N_k$, this
gives $N_kJ=N_k$. Hence the norm of the
abelian-layer coordinate of the word
is $(sum_i m_i)N_k(a)=0$.
This proves that the exceptional norm
vanishes on $Qcap A$. The other norms
were already zero. Conjugation by $Q$,
which surjects onto $B$, gives the same
conclusion on all the fibres in each
coinvariant class.

Three classes are full in the ambient
coset and therefore are full on $Qj$.
The remaining class, with its zero
norm on $Qcap A$, is either full or
wholly failing there. In the verified
example $j$ is a passing representative
in that class. Thus the split example
cannot retain its partial defect by
taking a single orbit subgroup.

### The adjacent trace is a commutator of opposite differences

Continue with cyclic coinvariants on the actual
abelianization and recenter at the exceptional
class. Let $u_i=\theta^i(u)$ with
$u_0u_1u_2u_3=1$, and put
$c=[u_0,u_1]$, $d=[u_1,u_2]$, and
$e=[u_0,u_2]$, with commutators written
$[x,y]=xyx^{-1}y^{-1}$. On the abelian
commutator subgroup put $r=R_{u_0}$,
$s=R_{u_1}$, $t=R_{u_2}$ and
$w=R_{u_3}=(rst)^{-1}$. Exact commutator
collection gives

$$
Jc=d,\qquad Jd=w(e+rd),\qquad Je=w(c-rsd),\qquad
J^3c=rw(c+se).
$$

For example $[x,yz]=[x,y]+R_y[x,z]$
and $[x,y^{-1}]=-R_y^{-1}[x,y]$
give the middle two identities after
substituting $u_3=(u_0u_1u_2)^{-1}$.
Applying $J$ to $Jd$ gives the last
identity, with the two terms in $d$
cancelling. Thus the exceptional trace
on the additive generator $c$ is

$$
N(c)=(1+rw)(c+d)+w(1+rs)e.
$$

There is also a group-theoretic expression
for this trace. Set $x=u_0u_2^{-1}$ and
$g=u_0u_1$. Then $\theta^2(x)=x^{-1}$,
so $(xj)^4=[x,\theta(x)]$. On the other
hand $z=g\theta(g)^{-1}=a x$, where

$$
a=R_{u_0}[u_1,u_2^{-1}]=-rt^{-1}d.
$$

Since $zj$ is conjugate to $j$ it has
fourth power one, and its norm is
$N_x=R_g N R_g^{-1}$. Here $z$ and $x$
give the same norm on the abelian layer.
Both $N$ and $N_x$ annihilate $4A$,
so precomposing either by an action of
$P$ leaves it unchanged. The fibre
formula gives

$$
[x,\theta(x)]=(xj)^4=-N_x(a)
  =R_g N(d)=R_g N(c).
$$

Consequently a putative counterexample
with cyclic coinvariants on the actual
abelianization is detected by the single
commutator $[u_0u_2^{-1},u_1u_3^{-1}]$.
This commutator has order at most two,
and its two inputs are both inverted
by $\theta^2$.

The subgroup $L=\langle x,\theta(x)\rangle$
has class at most three and its commutator
subgroup has order at most four. Indeed on
the earlier action algebra of $W$, with
$Y^2=0$ and $X^2=XY$, the two actions
$R_0R_2^{-1}$ and $R_1R_3^{-1}$ both
equal $I+XY$. The commutator $[x,\theta(x)]$
belongs to $W$. Its conjugates under $L$
therefore span at most this element and
its displacement by $XY$. Both have
order at most two, and the displacement
is central in $L$ because $(XY)^2=0$.

### The residue-two class reduces the commutator rank to two

With the same notation put $g=u_0u_1$ and
$h=\theta(g)=u_1u_2$. Their coinvariant class
is two, which is full. Also
$\theta^2(g)=u_2u_3=g^{-1}$. Thus
$(gj)^4=[g,h]=1$. Collecting that
commutator gives the exact relation

$$
0=c+s(e+rd),\qquad e=-s^{-1}c-rd.
$$

It follows that $A$ is generated additively
by $c,d=Jc$: these generate modulo two
because the actions of $P$ are trivial
there, and $A$ is a finite abelian
2-group. In particular its rank in the
actual-abelianization case is at most two.

Substituting the relation for $e$ in the
formula for $Jd$ gives
$J^2c=-ws^{-1}c$. The endomorphism
$L=I+J^2$ therefore sends $c$ into $4A$,
and does so for $d$ as well because it
commutes with $J$. The identity $J^4=I$
gives $2L=L^2$. From $L(A)\subseteq4A$
it follows that $2L(A)\subseteq4L(A)$,
so $L(A)$ is killed by two. The remaining
norm is $N=(I+J)L$.

If the norm is nonzero, the two cyclic
orders of $A$ must be distinct, since the
homocyclic case is already full. Write
them as $2^a<2^b$. If $a\le2$, then
$L(A)$ lies in the long cyclic factor and
is killed by two. The shift fixes the
order-two subgroup of that factor: its
projection to the short factor is zero
and the long diagonal entry is odd.
This would give $N=0$.

For $a\ge3$, write $J$ as a matrix in
a cyclic basis ordered short then long.
Its diagonal entries are odd. Its
upper-right entry is odd as well,
because $c,Jc$ span $A/2A$ and the
lower-left entry is even. The first
diagonal entry of $I+J^2$ vanishes
modulo four, since $L(A)\subseteq4A$.
The square of the first diagonal entry
of $J$ is one modulo four, so the
product of the two off-diagonal entries
is two modulo four. Thus the lower-left
entry has binary valuation one. The
order of its source cyclic factor
requires divisibility by $2^{b-a}$,
hence $b=a+1$.

The $64A$ depth bound for the nonzero
norm also requires $b\ge7$. Consequently
an example in the actual-abelianization
case must have
$P'\cong C_{2^a}\oplus C_{2^{a+1}}$
for $a\ge6$.

### The full quartic law for cyclic coinvariants on the actual abelianization

The remaining adjacent-order case is also
full. Suppose otherwise, so by the preceding
reduction $A=C_{2^a}\oplus C_{2^{a+1}}$ for
$a\ge6$. Use the cyclic basis ordered short
then long, and put $R=R_u$, $T_k=R^kJ$ and
$L_k=I+T_k^2$.

The $T_k$ act as $J$ on both $A/2A$ and
$A[2]$. For the latter, a displacement with
image in $4A$ kills order-two coordinates
when the two cyclic exponents differ by only
one. In the natural bases the shift acts
by the upper transvection on $A/2A$ and the
lower transvection on $A[2]$: its upper-right
entry is odd and its lower-left entry has
valuation one. Furthermore $T_k^2+I$
has image in $4A$ because $J^2+I$ does and
$T_k$ and $J$ agree modulo $4A$. As
$T_k^4=I$, the identity $L_k^2=2L_k$
again forces $2L_k(A)=0$. Thus $L_k$
induces a linear map from $A/2A$ to
$A[2]$, intertwining the two transvections
because it commutes with $T_k$.

The matrix of that map has the form
$\begin{pmatrix}0&b_k\\ b_k&d_k\end{pmatrix}$
over $\mathbb F_2$: equating its products
with the two transvections gives the zero
entry and the repeated one. The norm
$N_k=(I+T_k)L_k$ is consequently zero exactly
when $b_k=0$. The coefficient $b_k$ is zero
exactly when the upper-right entry of $L_k$
in the original cyclic basis is zero modulo
$2^a$. On the homocyclic quotient
$A/2^a A$ that entry equals the upper-right
entry of $T_k$ times $\operatorname{tr}(T_k)$.
The former is odd. Hence the exceptional
norm is detected by the trace
$f(k)=\operatorname{tr}(R^k J)$ on
$A/2^a A$.

Cayley–Hamilton for the two-by-two matrix
$R$ on this quotient gives

$$
f(k+2)-\operatorname{tr}(R)f(k+1)
       +\det(R) f(k)=0.
$$

The determinant of $R$ is a unit.
The full classes at $k=1,2$ give
$f(1)=f(2)=0$, so the recurrence forces
$f(0)=0$ and hence $N_0=0$, a contradiction.

Thus for finite powerful metabelian
2-groups with cyclic shift coinvariants of
$P/P'$, a quartic passing density above
$3/4$ forces the full law. This allows
arbitrary cyclic orders in the commutator
subgroup. Coinvariants of order below
four were already covered by the
twisted-conjugacy bound.

### The class-two polarization for two generating shift orbits

Let $P$ be finite powerful metabelian with
$A=P'$ and $B=P/A$, and suppose the shifted
quartic density exceeds $3/4$. The quotient
$P/2A$ has class at most two because
$[A,P]\subseteq4A$. Its passing density is
at least the original density, so the
class-two fibre gap gives the full quartic
law on that quotient.

Write $V=B/2B$, let $D=\theta-I$ on $V$,
and let $\beta:\bigwedge^2V\to A/2A$
be the surjective commutator map. Since
the abelian quotient norm vanishes,
$D^3=0$. Polarize the full law on $P/2A$
by collecting the word on a product of
two elements. The cross commutators are
$\sum_{i<j}\beta(\theta^j x\wedge\theta^i y)$.
Expanding the four powers of $I+D$
therefore shows that $\beta$ kills

$$
x\wedge D^2y+Dx\wedge Dy+Dx\wedge D^2y
  +D^2x\wedge y+D^2x\wedge D^2y
$$

for every $x,y$. Replacing $x$ by $D^2x$
gives $\beta(D^2x\wedge D^2y)=0$.
Replacing $x$ by $Dx$ then gives
$\beta(Dx\wedge D^2y)=\beta(D^2x\wedge Dy)$.
In particular $I+J+J^2+J^3$ is zero on
$A/2A$, since its action on $x\wedge y$
reduces to those last two wedge terms.

When the coinvariants of $B$ are
$C_2\times C_2$, the nilpotent operator
$D$ on $V$ has two Jordan blocks of
length at most three. The commutator
module $A/2A$ is a quotient of

$$
J_2\oplus J_2\oplus J_3\oplus J_3,
$$

where $J_m$ denotes one unipotent block
of length $m$ over $\mathbb F_2$.
To compute the universal module, start
with two length-three blocks with bases
$e_0,e_1,e_2$ and $f_0,f_1,f_2$ and
$De_i=e_{i+1}$, $Df_i=f_{i+1}$, with the
last vector sent to zero. Shorter blocks
are quotients. The same-orbit relations
kill $e_1\wedge e_2$ and $f_1\wedge f_2$.
Each same-orbit quotient is then a
length-two block. For the cross quotient
write $E_{ij}=e_i\wedge f_j$. The
polarization kills exactly the span of

$$
E_{22},\quad E_{12}+E_{21},\quad
E_{02}+E_{11}+E_{12}+E_{20}.
$$

Indeed applying the polarization to the
basis pairs gives those three vectors
and their sums. On this six-dimensional
cross quotient, $J-I$ sends $E_{01}$ to
$E_{20}$ and then to $E_{12}$. It sends
$E_{00}$ first to
$E_{10}+E_{01}+E_{02}+E_{20}+E_{12}$
and then to $E_{02}+E_{20}$. These two
chains are independent and span the
cross quotient. This gives the two
length-three blocks above.

Thus the first commutator layer has a
specific shift module forced by the
quartic law. This uses only the
class-two quotient; the exceptional
norm, if one survives, takes values
deeper in the original abelian layer.

### Involutory paired actions give a uniform power law

Let $A$ be an abelian normal subgroup of
the finite 2-group $P$, invariant under a
quartic shift $j$ with $j^4=1$ and $P/A$ abelian.
Assume the $P$-action displacements send
$A$ into $4A$, and that every paired action
$R(JRJ^{-1})$ has square one, where $J$
is the original shift action. This holds
if $J^2$ centralizes the action image.
At passing density above
$3/4$ every shifted norm on $A$ is zero.
In particular $(xj)^{16}=1$ for every
$x\in P$. No bound on the cyclic orders
of $A$ or on the number of coinvariants
is needed.

The abelian quotient has the full law
by majority, so every shifted fourth
power belongs to $A$. Fix an arbitrary
representative in $Pj$ and write $J$ for
its action on $A$. This action satisfies
$J^4=I$ even if the representative has
nontrivial fourth power, because $A$
centralizes itself. The paired-action
hypothesis still holds, since changing
the representative multiplies $J$ by
a $P$-action and the action image is
abelian.

For a $P$-action $R$ write $D_R=R-I$,
$S_R=RJRJ^{-1}$ and $L_R=S_R-I$.
Then $(RJ)^2=S_RJ^2$ and by
hypothesis $S_R^2=I$. As above $L_R(A)\subseteq4A$
and $2L_R=-L_R^2$ imply $2L_R(A)=0$.
Every $D_T$ commutes with $L_R$ and
$D_T(A)\subseteq4A$, so $D_T L_R=0$.
Also $S_{RT}=S_RS_T$, and
$L_RL_T=0$ gives $L_{RT}=L_R+L_T$.

Let $N_R$ be the norm of $RJ$ on $A$,
and let $U=J(I+J^2)$. Expanding
$(I+RJ)(I+S_RJ^2)$ gives

$$
N_R=N_I+D_R U+(I+J)L_RJ^2.
$$

The omitted product is zero because
$JL_RJ^{-1}$ is another paired
displacement and is killed by $D_R$.
For any two $P$-actions the formula
therefore gives

$$
N_{RT}-N_R-N_T+N_I=D_RD_T U.
$$

More than half of the $P$-elements have
zero norm at the chosen shift: any
nonzero norm permits at most half
passing in its fibre, while the
original density exceeds $3/4$.
A subset of a finite group of size
greater than half contains elements
$x,y,xy$ simultaneously. Fix $x$ in
the subset and intersect it with its
left translate by $x^{-1}$ to find $y$.
Thus there are actions $R,T$ with
$N_R=N_T=N_{RT}=0$.

For these actions the rectangle identity
gives $N_I=D_RD_T U$. Multiplying
$N_R=0$ by $D_T$ gives
$D_TD_R U=-D_T N_I$, since the term
containing $L_R$ and its conjugate by
$J$ is killed. Thus
$T N_I=0$. As $T$ is invertible,
$N_I=0$. The reference representative
was arbitrary, so every norm vanishes.
Its own fourth power belongs to $A$
and is fixed by its action. The norm
therefore kills four times that power,
giving the sixteenth-power law.

In particular, if the coinvariant
group has order at most four, the
quartic law itself is full. With
zero norms each coinvariant class
is either full or wholly failing,
by twisted conjugacy. The latter
would cost at least $1/4$ of the
original coset. This covers the
case $C_2\times C_2$ with a squared
shift centralizing the action.

More generally suppose all paired actions
have order dividing $2^k$ for a fixed
$k\ge1$. The displacement-order identity
for automorphisms congruent to the identity
on $A/4A$ shows that $(S_R-I)A$ is killed
by $2^k$. On $2^{k-1}A$ the paired
displacements are therefore killed by
two and have square zero, so the paired
actions there are involutory. Apply the
same rectangle argument on $2^{k-1}A$:
the original zero-norm representatives
still give a strict majority of zero
norms on this smaller invariant module.
It follows that $2^{k-1}$ kills every
norm image on $A$. Evaluating a norm at
the representative's own fourth power
now gives the uniform equation
$s^{2^{k+3}}=1$ throughout the coset.

### A uniform sixteen-power law without a paired-order hypothesis

Let $P$ be a finite 2-group and $A$ a
shift-invariant abelian normal subgroup
with $P/A$ abelian. Suppose the
$P$-action displacements send $A$ into
$4A$. A shifted quartic passing density
above $3/4$ forces $s^{16}=1$ for every
$s\in Pj$, with arbitrary cyclic orders
of $A$ and arbitrary paired actions.
In particular it holds for every finite
powerful metabelian 2-group, by taking
$A=P'$.

Indeed the quartic law is full on $P/A$
by majority. For $s=xj$, write
$T_s=\operatorname{Ad}(s)|_A$ and
$N_s=I+T_s+T_s^2+T_s^3$. Since $s^4$
belongs to $A$, $T_s^4=I$. More than
half of the representatives have
$N_s=0$ on $A$: a nonzero norm permits
at most half passing in its $A$-fibre,
and the overall density exceeds $3/4$.

Modulo $16A$, the map $x\mapsto N_{xj}$
is a constant plus an additive
homomorphism into
$\operatorname{Hom}(A,A/16A)$.
To see this, write $R_x=I+D_x$ for the
$P$-action on $A$. Products containing
two displacements land in $16A$,
even with powers of the shift action
between them. Thus the expansion of
each $(R_xJ)^i$ has only constant and
linear terms modulo $16A$, and
$D_{xy}=D_x+D_y+D_xD_y$ reduces to
$D_x+D_y$. The strict majority of zero
norms forces the entire affine map
to vanish, so $N_s(A)\subseteq16A$.

The operator identity $N_s^2=4N_s$
now gives
$4N_s(A)=N_s(N_s(A))\subseteq16N_s(A)$.
It follows by finiteness that
$4N_s(A)=0$, so $N_s$ kills $4A$.
On the other hand $P/[A,P]$ has class
at most two. The projected passing
density still exceeds $3/4$, so the
class-two fibre gap puts $s^4$ in
$[A,P]\subseteq4A$ for every $s$.
Since $s$ fixes its own fourth power,
$N_s(s^4)=4s^4$ in additive notation.
The norm kills this input, giving
$s^{16}=1$.

The same argument gives a uniform bound
at any strict majority. Let $\delta>1/2$
be the passing fraction and choose
an integer $c\ge0$ with
$\delta>1/2+2^{-(c+2)}$. Reduce the
affine norm map further modulo
$16A+A[2^c]$. If it is nonzero at all,
its support has density at least one
half. Every point of that support has
a norm value of order at least
$2^{c+1}$, so its fibre passes at most
a fraction $2^{-(c+1)}$. This contradicts
the choice of $c$. Hence after quotienting
by $A[2^c]$ every norm has image in
sixteen times that quotient. The same
operator identity shows that its image
there is killed by four, so on $A$ the
norm images are killed by $2^{c+2}$.
Evaluating on the representative's
own fourth power gives the global
equation $s^{2^{c+6}}=1$ throughout the
coset. The sharper exponent sixteen
above $3/4$ uses the class-two quotient
to place the fourth powers in $4A$.

### Any positive quartic density gives a bounded-index shifted identity

Let $P$ be a finite 2-group and $A$ an
abelian normal subgroup with $P/A$
abelian. Suppose the shift normalizes
$P$ and $A$, and that the $P$-action
displacements on $A$ have image in
$4A$. A shifted quartic passing
fraction $\delta>0$ gives an identity
on $P$ with degree bounded in terms
of $\delta$ alone and a coefficient
in the original shifted coset.

Recenter at a passing representative
$j$, so that $j^4=1$. In the abelian
quotient the passing cosets form the
kernel of an additive norm. Let $P_0$
be its preimage, of index $m$. Every
original pass is in $P_0j$, where the
relative density is $\delta_0=m\delta$.
In particular $m\le1/\delta$, and for
every $s\in P_0j$ one has $s^4\in A$
and $T_s^4=I$ on $A$.

Choose $c\ge0$ such that
$\beta=2^{-(c+1)}\le\delta/2$, and reduce
the norm map modulo $16A+A[2^c]$.
As in the majority proof, this is a
constant plus a homomorphism on $P_0$.
Outside its zero fibre the norm image
has an element of order at least
$2^{c+1}$, so the passing fraction in
each such $A$-fibre is at most $\beta$.
Since $\delta_0>\beta$, the zero fibre
is nonempty and contains an actual
pass $t\in P_0j$. It is a coset of
the kernel $H$ of that homomorphism,
of index $q$ in $P_0$. Counting gives

$$
\delta_0\le \frac1q+\left(1-\frac1q\right)\beta,
\qquad
[P:H]=mq\le\frac{2}{\delta}.
$$

Every $s\in Ht$ has its reduced norm
zero. On $A/A[2^c]$ the norm image
lies in sixteen times the quotient.
As before $N_s^2=4N_s$ forces that
image to be killed by four there.
Thus $2^{c+2}N_s=0$ on $A$. Applying
it to $s^4$ gives $s^{2^{c+6}}=1$
on the entire coset $Ht$.

Finally take $M=[P:H]!$. The permutation
action on the cosets of $H$ gives
$x^M\in H$ for every $x\in P$.
Substitution yields the positive identity

$$
(x^M t)^{2^{c+6}}=1\qquad(x\in P).
$$

For a cover of a finite powerful
metabelian 2-group by $r$ shifted
fourth-power tests, take $A=P'$ and
choose a test of density at least
$1/r$. Powerful embedding gives the
image-containment hypothesis. The
positive identity then has degree at
most $(2r)!2^{c+6}$, with any $c\ge0$
such that $2^c\ge r$. This is uniform
over the covered finite groups; the
coefficient $t$ may depend on the
particular group and cover. If the
original shifts lie in $P$, then so
does $t$, and this is an ordinary
positive identity in $P$.

The same bounded-index argument covers a
shifted $n$-th power whenever the action
displacements have image in $2^a A$ and
$m=v_2(n)<2a$. Normalize $j$ at a passing
element and pass to the kernel of the
abelian quotient's $n$-term norm just as
above. The operator norm is affine modulo
$2^{2a}A$, and its square is $n$ times the
norm. With $c$ chosen as above, this gives
an index at most $2/\delta$ and a coset
on which the norm images, after
quotienting by $A[2^c]$, lie in
$2^{2a}$ times the quotient. In a finite
abelian 2-group multiplication by the
odd part of $n$ is invertible. Therefore
$nN(A)=N^2(A)\subseteq2^{2a}N(A)$
forces $2^m$ to kill the reduced norm
image. The original norm image is
killed by $2^{m+c}$. Its value at $s^n$
is $n s^n$, so the coset law is
$s^{n2^{2m+c}}=1$. The factorial
substitution extends this to a
positive identity on $P$ of bounded
degree. In particular action image
containment in $4A$ handles shifted
eighth powers as well as fourth powers.

The constants are uniform enough for
arbitrary direct products of finite
groups covered by at most $r$ such tests,
with shifts internal to each factor
and a common finite list of allowed
test degrees. Choose a dense test in
each factor and use a common multiple
of the factorial and coset exponents
in the factor identities. The tuple of
the chosen coefficients is an element
of the direct product and yields a
single positive identity there.

### Ordinary positive covers bound exponent in powerful groups of bounded derived length

Let $P$ be a finite powerful 2-group of
derived length at most $d$. Suppose a fibre
of an ordinary positive word of degree
$n\ge1$, with coefficients in $P$, has
density $\delta>0$. Put $B=P/P'$ and
$m=\exp B$. Then

$$
m\le n/\delta,\qquad
\exp P\mid m^{\,2^d-1}.
$$

In fact the word in $B$ has the form
$x^n b$ for one constant $b$, since its
coefficients lie in $P$. The projected
fibre is contained in a coset of $B[n]$.
As the projection has equal-sized fibres,
$[B:B[n]]\le1/\delta$. The exponent of
$B[n]$ divides $n$ and that of the quotient
divides its order. Hence $m$ divides
$n[B:B[n]]$.

For the exponent lift, first suppose $P$
is metabelian and put $A=P'$. Each
conjugation action $R$ of $P$ on $A$
has order dividing $m$, since $x^m\in A$
for all $x\in P$ and $A$ is abelian.
Powerful embedding gives
$(R-I)A\subseteq4A$. Such an action has
displacement image with exponent dividing
its order. Indeed for $U=R-I$,
$(R^2-I)A=(2U+U^2)A=2U(A)$:
the inclusion into $2U(A)$ and the reverse
inclusion modulo $4U(A)$ follow from
$U^2(A)\subseteq4U(A)$, and finiteness
gives equality. Iteration proves the
claim for any power-of-two order.
Thus $[A,P]$ has exponent dividing $m$,
as it is generated in the abelian group
$A$ by the displacement images.

In $P/[A,P]$ the commutator subgroup is
central and the abelianization still
has exponent dividing $m$. Therefore
each commutator in this quotient has
order dividing $m$, by the class-two
identity $[x^m,y]=[x,y]^m$. Hence
$A/[A,P]$ has exponent dividing $m$,
and $A$ has exponent dividing $m^2$.
This proves the exponent lift for
derived length two.

For larger $d$, apply the metabelian
bound in $P/P''$ to obtain
$\exp(P'/P'')\mid m^2$. The derived
subgroup $P'$ is itself powerful, by
powerful embedding. Induction therefore
gives $\exp P'\mid (m^2)^{2^{d-1}-1}$.
Lifting through $P/P'$ adds one more
factor of $m$, proving the formula.

Consequently, a cover by $r$ ordinary
positive equations of degrees at most
$D$ implies $\exp P\le (rD)^{2^d-1}$.
This follows by choosing a fibre with
density at least $1/r$. The exponent
bound gives a parameter-free positive
identity and works for mixed degrees
and independently placed coefficients.
The same conclusion holds for a
residually finite 2-group of derived
length at most $d$ whose finite quotients
are powerful 2-groups. The cover
projects to every quotient and gives
a uniform bound there, so all elements
satisfy a common power identity by
residual finiteness.

The same bound also holds for a directed
union of finite powerful 2-groups of
derived length at most $d$. For any
element, choose a finite stage containing
it and all the coefficients of the
cover. The cover restricts to that stage
and the uniform exponent bound applies
there. This is a quantitative refinement
of the earlier qualitative exclusion of
solvable groups.

### A dense quartic fibre has only boundedly many split socle coordinates

Let $S$ be a product of nonabelian finite
simple groups. Fix four automorphisms of
$S$, and suppose a fibre of their pointwise
product has density at least $\delta>0$.
Call an output coordinate split if its
four inputs come from more than one simple
factor. Then the orders of the split
factors, and the number of split coordinates,
are bounded solely in terms of $\delta$.

In a split row, choose an input factor
that appears at most twice. Holding all
the other inputs fixed reduces the row
equation to a fibre in that one factor
$L$. For one occurrence there is only
one solution. For two occurrences, the
intervening fixed values are absorbed
into a target and an inner conjugation,
giving $\alpha(x)\beta(x)=b$ for
isomorphisms from $L$ to the output
factor. If the fibre is nonempty,
translate by one solution. The equation
becomes a product of two automorphisms
of $L$ equal to one, so its transformed
solutions are the elements inverted by
one automorphism of $L$. Bors's inversion
bound gives fraction at most
$|L|^{-\eta}$ for an absolute $\eta>0$,
since the solvable radical of $L$ is
trivial. The one-occurrence bound also
has this form after decreasing $\eta$.
[Bors, Theorem 1.1.3(1)](https://arxiv.org/abs/1601.04311)

Thus any split row in a fibre of density
$\delta$ uses factors of order at most
$\delta^{-1/\eta}$. To count the rows,
select split rows greedily with disjoint
sets of all their input coordinates.
Each row uses at most four input
coordinates, and each input coordinate
occurs in at most four rows, since
each automorphism permutes the factors.
Each selection removes at most sixteen
rows. The selected equations use disjoint
random inputs and each has probability
at most $60^{-\eta}$, so there are at
most $\log(1/\delta)/(\eta\log60)$ of them.
This bounds the total number of split
rows as claimed.

A row with four occurrences from one
input factor uses up that input under
all four automorphisms. Its input
therefore appears nowhere else. These
rows give mutually independent
single-factor quartic fibres, independent
also of the subsystem of split rows.
Consequently the remaining obstruction
to a uniform socle bound is the
single-factor quartic fibre estimate.

### A field-size bound for automorphic fibres on projective special linear groups

Let $q=p^f$, let $n\ge2$, and let $L$ be
the simple group $\operatorname{PSL}_n(q)$.
For any $d$ automorphisms $\alpha_i$ of
$L$, the normalized positive map
$x\mapsto\prod_{i=1}^{d}\alpha_i(x)$
has every fibre of density at most

$$
\min\bigl(1,\,(d-1)/q+dq^{-1/d}\bigr).
$$

In particular the quartic bound tends to zero
as the field grows, uniformly in the rank and
the independently placed coefficient actions.

Lift each automorphism to $\operatorname{SL}_n(q)$
as a product of conjugation by an invertible
matrix, a power of Frobenius, and possibly the
inverse-transpose map. This is the standard
description of the automorphisms of the
projective special linear groups.
[Automorphism description](https://www.m-hikari.com/imf-password/25-28-2006/darafshehIMF25-28-2006.pdf#page=8)
By precomposing all the actions with a common
power of Frobenius, rotate their field
exponents modulo $f$. Cutting at a largest
gap among the $d$ exponents puts them all
between zero and $f-f/d$. Write these
exponents as $e_1,\ldots,e_d$.

Sample independent uniform $A,B$ in
$\operatorname{SL}_n(q)$ and uniform
$t\in\mathbb F_q$, and evaluate at

$$
X(t)=A(I+tE_{12})B.
$$

For every fixed $t$, the matrix $X(t)$ is
uniform in $\operatorname{SL}_n(q)$.
Under inverse-transpose the middle factor
becomes $I-tE_{21}$, and the two outside
factors become inverse-transposes in the
same order. Thus under each lifted action
the resulting matrix is a polynomial in
$t$ with constant term and exactly one
positive degree $p^{e_i}$, whose coefficient
is a nonzero rank-one matrix $u_i v_i^T$.
Conditional on $A$, $u_i$ is fixed and
$v_i^T$ is uniform among the nonzero rows
as $B$ varies. This follows from
transitivity of the special linear group
on nonzero rows, and from Frobenius and
inverse-transpose being permutations of it.

The coefficient of degree
$D=\sum_i p^{e_i}$ in the product is the
product of the rank-one coefficients.
It is nonzero unless one of the $d-1$
adjacent pairings $v_i^Tu_{i+1}$ vanishes.
Each pairing vanishes with probability
$(q^{n-1}-1)/(q^n-1)<1/q$; independence
between the pairings is unnecessary.

For any $A,B$ with nonzero leading
coefficient, that coefficient has rank
one. It therefore lies outside the line
spanned by an invertible matrix lifting
the target projective element. Choose
a matrix linear functional that kills
the target line and is nonzero on this
coefficient. Every solution on the line
$X(t)$ is a root of the resulting
nonzero scalar polynomial, so there
are at most $D$ such values of $t$.
This also handles every central multiple
of the target with the same polynomial.
Finally $D\le d q^{1-1/d}$, and averaging
with the probability of a zero adjacent
pairing proves the bound.

The same bound holds for projective symplectic
groups when the coefficient actions lift to
similitude conjugations and field maps. In
particular this covers all their automorphisms
in odd characteristic.
[Symplectic automorphisms](https://doi.org/10.1016/j.jalgebra.2018.03.008)
Use a symplectic basis with first hyperbolic
pair in positions $1,2$ and replace
$\operatorname{SL}_n(q)$ by
$\operatorname{Sp}_{2n}(q)$ in the sampling.
The factor $I+tE_{12}$ is the symplectic
transvection in that pair. The symplectic
group is transitive on its nonzero vectors
and hence on nonzero rows, so the adjacent
pairing probability is again bounded by
$1/q$. Each lifted action preserves the
rank-one leading form, and the same projective
line argument applies. The exceptional
length-changing graph automorphism in
dimension four and characteristic two requires
a separate estimate.

For projective special unitary groups
$\operatorname{PSU}_n(q)$ with $n\ge3$ and
$q\ge3$, the same argument gives the bound
$(d-1)/(q-1)+dq^{-1/d}$. Work over
$\mathbb F_{q^2}$ with the standard Hermitian
form, choose an isotropic nonzero column $v$,
and use $I+t\lambda vv^\dagger$ for
$t\in\mathbb F_q$, where $\lambda\ne0$
has field trace zero. This is a unitary
rank-one transvection of determinant one.
The automorphisms here lift to inner-diagonal
and field actions; inverse-transpose is
field conjugation in the standard Hermitian
model. On the parameter $t$ the Frobenius
exponents are taken modulo $f$, not $2f$,
so the same cyclic-gap bound applies.
[Linear and unitary automorphisms, Lemma 6](https://www.mathnet.ru/links/ad24bbab5ac677b8093448b050d21a9d/sm9698_eng.pdf)

The special unitary group is transitive
on nonzero isotropic vectors. An isometry
taking one such vector to another follows
from Witt extension, and its determinant
can be adjusted in the orthogonal complement
of a hyperbolic plane containing the target
vector while fixing that vector. A uniform
isotropic row has probability at most
$1/(q-1)$ of lying in any given hyperplane.
Indeed there are at most $q^{2n-2}$ vectors
in that hyperplane. In an orthonormal basis,
fixing the first $n-2$ coordinates leaves
at most $q+1$ choices of the next coordinate
whose partial norm sum vanishes. For each
other choice there are $q+1$ choices of the
last coordinate giving total norm zero.
This gives at least
$q^{2n-4}(q^2-q-1)(q+1)\ge(q-1)q^{2n-2}$
nonzero isotropic vectors. Invertible
coefficient matrices may change the
hyperplane being tested, which does not
affect this bound. The rank-one leading
coefficient and the projective target-line
step are then as in the linear case.

### Rank-two orthogonal lines give the field-size bound

Let $Q$ be a nondegenerate quadratic form
in dimension $m\ge5$ over $\mathbb F_q$,
with Witt index at least two, and suppose
$P\Omega(Q)$ is simple. Consider coefficient
actions which lift on $\Omega(Q)$ to
conjugation by invertible matrices composed
with field maps. Then a degree-$d$ automorphic
positive fibre has density at most

$$
\min\bigl(1,\,16(d-1)/q+dq^{-1/d}\bigr).
$$

The stated lift hypothesis is the ordinary
semilinear description for orthogonal
groups outside triality, with the
characteristic-two odd-dimensional case
treated in the symplectic family.
[Orthogonal automorphisms](https://cjhb.site/Files.php/Books/Book%20Series/GTM/GTM251.The.Finite.Simple.Groups%2C.Robert.A..Wilson.9781848009875.pdf#page=89)

Take two hyperbolic pairs $e_1,f_1$ and
$e_2,f_2$ and let $M f_1=e_2$,
$M f_2=-e_1$, with $M$ zero on the
other basis vectors. Then $I+tM$
preserves $Q$, and $M$ has square zero
and rank two. For $q>2$, conjugating
by a diagonal isometry scaling $e_1$
by $\lambda\ne1$ and $f_1$ by
$\lambda^{-1}$ sends $M$ to $\lambda M$.
Thus every $I+tM$ is an orthogonal
commutator and belongs to $\Omega(Q)$.
The small-field bound is automatic.
The commutator subgroup $\Omega(Q)$
has index at most four in the full
isometry group.
[Orthogonal commutator subgroups](https://www.math.wm.edu/~vinroot/SubOrthoReal.pdf#page=3)

Sample independent uniform $A,B$ in
$\Omega(Q)$ and evaluate at
$A(I+tM)B$. Rotate the field exponents
by a largest gap as in the linear
case. The degree-$p^{e_i}$ leading
coefficient of each transformed
factor is rank two. Factor it as a
full-rank two-column matrix times a
full-rank two-row matrix. The product
of leading coefficients has rank
two if each adjacent two-by-two
pairing is invertible.

Fix $A$ and one such pairing. The
pairing is singular only if some
line in its fixed two-dimensional
column space maps, under the
Frobenius transform of $B$, into
the kernel of the two-row matrix.
The latter kernel has codimension
two. Conjugating matrices are
absorbed in the fixed column space
and the kernel. Thus it suffices to
bound the orbit probability for
any fixed nonzero vector, whether
singular or nonsingular.

For any quadratic value $a$, the
set of nonzero vectors of value $a$
has size at least $(q-1)q^{m-2}$:
use a hyperbolic pair, choose its
first coordinate nonzero and the
remaining $m-2$ coordinates freely,
and solve uniquely for the second
coordinate. Witt extension makes
this set an orbit of the isometry
group, so its orbit under $\Omega$
has size at least a quarter as
large. In a codimension-two
subspace the equation $Q=a$ has
at most $2q^{m-3}$ solutions by
the degree-two polynomial bound.
The restricted polynomial is
nonzero if $a\ne0$ by its constant
term, and if $a=0$ because a
totally singular subspace cannot
have dimension $m-2$ when $m\ge5$.
This also applies to the
Frobenius transform of $Q$.
Taking the union over the $q+1$
lines bounds the singular-pairing
probability by
$8(q+1)/(q(q-1))\le16/q$.

On every sample with invertible
adjacent pairings the leading
coefficient has rank two and hence
lies outside the projective target
line, whose nonzero matrices
have rank $m$. The scalar polynomial
argument bounds the passing fraction
in $t$ by $dq^{-1/d}$. Averaging over
$A,B$ now gives the claimed estimate.

### A radical-index bound when the socle factors are covered by the field estimates

Suppose a finite group $G$ has a fibre
of an ordinary positive word of degree
at most four and density $\delta>0$.
Let $H=G/\operatorname{Rad}(G)$ and
$S=\operatorname{Soc}(H)$. Assume that
each factor of $S$ belongs to the
families covered by the linear,
unitary, symplectic or orthogonal
estimates above, or to a fixed finite
list of simple groups. Then $|H|$
is bounded in terms of $\delta$ and
that finite list.

Projecting to $H$ retains the fibre
density lower bound. Restrict to a
coset of $S$ where the relative
density is at least $\delta$, and move
the fixed coefficients to the right.
This gives an automorphic fibre on
$S$, with the same degree. In the
split rows the one- or two-occurrence
estimates bound the factor orders.
In the single-factor rows the field
bounds above apply. Bors's automorphic
fibre theorem bounds the classical
Lie ranks in terms of $\delta$ and
the degree, now applied to the
normalized original equation on $G$.
Thus every factor of $S$ has order at
most some common $M$.
[Bors, Theorem 1.2.2](https://arxiv.org/abs/1608.00131)

For degrees at most four, Bors's
strong multiplicity theorem gives
nonconstancy on every simple factor,
including for each split variation
of the word. An automorphic fibre
is a coset-word fibre after moving
the automorphisms to the right in
the holomorph. Therefore no row is
identically equal to its target.
Its input set has at most four
factors, each of order at most $M$,
and its passing fraction is at
most $1-M^{-4}$.
[Bors, Proposition 6.1 and the definition of very strong multiplicity bounding](https://arxiv.org/abs/1703.00408)

Select rows with disjoint input
sets greedily as before. If there
are $k$ factors, at least $k/16$
independent rows can be selected,
so $\delta\le(1-M^{-4})^{k/16}$.
This bounds $k$ and therefore
$|S|$. A radical-free finite group
centralizes its socle trivially,
so $H$ embeds in $\operatorname{Aut}(S)$
and $|H|$ is bounded as claimed.
In a cover of fixed size a fibre
of density at least the reciprocal
of that size always exists.

### The adjoint line handles length-preserving graph actions

For a fixed split root system $\Phi$,
the field-size argument also works
in the adjoint Chevalley representation.
It gives a bound of the form

$$
C_\Phi(d-1)/q+2d q^{-1/d}
$$

for degree-$d$ automorphic positive
fibres, provided the graph parts of
the coefficient actions preserve
root lengths. This includes the
triality actions in split $D_4$.

Choose a long root $\alpha$. On a
Chevalley basis, the adjoint action
of its root element $x_\alpha(t)$
is polynomial of degree two. Its
quadratic coefficient has rank one:
it sends the $-\alpha$ root vector
to minus the $\alpha$ root vector
and vanishes on the other basis
vectors. Indeed the integral root
formula on the opposite root vector
is $e_{-\alpha}+t h_\alpha-t^2e_\alpha$.
On a different root vector a term
of degree at least two would require
roots at distance at least twice
the length of $\alpha$, which is
possible only for the antipodal
pair. On the Cartan part the action
is linear in $t$.
[Integral adjoint root formulas](https://docs.magma-maths.org/LieTheory/ChevalleyGroups/cst-presentations.html)

Sample $A x_\alpha(t) B$ with
$A,B$ independent uniform in the
finite simple group. Inner-diagonal
and length-preserving graph actions
lift to linear conjugations on the
Chevalley Lie algebra, with field
actions applied to entries. After
rotating the field exponents, the
leading degrees are $2p^{e_i}$,
and the leading coefficients are
rank one as in the linear case.

For an adjacent pairing, conditional
on $A$ the relevant column vector
is a nonzero scalar multiple of a
long-root vector moved by the
connected algebraic group. The row
functional before multiplication
by the random $B$ is, up to fixed
linear transformations, extraction
of the opposite root coefficient.
The coefficient as a regular
function of $B$ is nonzero over
the algebraic closure: the Weyl
group is transitive on long roots,
so the column can be moved to
the root space detected by that
functional. This argument also
covers the diagonal factors, which
normalize the root-vector orbit
over the algebraic closure.

The probability that such a
nonzero matrix coefficient vanishes
on uniform finite-group input is
$O_\Phi(1/q)$ uniformly in the
chosen row and column. For a direct
proof use the standard root
parametrization of the big cell,
using positive and negative root
coordinates in $\mathbb F_q$ and
coroot torus coordinates in
$\mathbb F_q^\times$. Its image
lies in the group and is Zariski
dense over the algebraic closure.
The adjoint matrix entries in the
parameters are Laurent polynomials
of bounded degree depending only
on $\Phi$. For every fixed finite
group element $b$, evaluating the
matrix coefficient on the
parametrized product times $b$
therefore gives a nonzero
polynomial of bounded degree
after clearing torus denominators.
The polynomial zero bound on
the parameter grid is $O_\Phi(1/q)$.
Averaging over uniform $b$ gives
the same bound on uniform group
input, since multiplication by
every parametrized product
preserves the uniform distribution.
[Bruhat and root coordinates](https://openmaths.org/courses/AG-LTF/support/the-field-with-one-element--counting-over-finite-fields-and-the-limit-q-1.html)

A union bound now controls bad
adjacent pairings. Outside them,
the rank-one leading coefficient
of the product is nonzero and
lies outside the target line.
The same scalar-polynomial
test in $t$ bounds the fibre
by its total degree divided by
$q$, at most $2d q^{-1/d}$.

### Ordinary diagram twists retain the adjoint estimate

For the ordinary twisted types
${}^2A$, ${}^2D$, ${}^2E_6$ and
${}^3D_4$, the adjoint-line estimate
$C_\Phi(d-1)/q+2d q^{-1/d}$ also holds.
Here $q$ is the defining field
and the type is fixed in the constant.
The finitely many small exceptional
isomorphisms can be absorbed in it.
[Steinberg fixed points and automorphisms](https://paperzz.com/doc/7130367/on-finitely-generated-profinite-groups--ii)

Let $K=\mathbb F_{q^r}$, with $r=2$ or
$3$. The defining Steinberg map is a
pinned diagram permutation followed
by $q$-Frobenius. The highest root is
long and fixed by the permutation.
On its root parameter the diagram
lift is multiplication by a sign.
The fixed root subgroup thus contains
the line $x_\alpha(\lambda t)$ for
$t\in\mathbb F_q$ and a fixed nonzero
$\lambda\in K$ satisfying the signed
Frobenius equation. On the adjoint
representation the quadratic coefficient
is still nonzero and of rank one.
The coefficient actions have the
same inner-diagonal and length-preserving
linear lifts as in the split case.
Their field maps act on $K$, but their
exponents on $t$ are taken modulo $f$
for $q=p^f$, so the largest-gap degree
bound is unchanged.

For the pairing estimate, construct
bounded-degree rational coordinates
over $\mathbb F_q$ with dense image
in the big cell of the simply
connected cover. On either unipotent
radical, take ordered split root
coordinates in $K$, arranged by
height. At each height the
Steinberg map acts by a signed
permutation and $q$-Frobenius, plus
a polynomial in the lower-height
coordinates. The latter term comes
from collecting root factors, so
its degree is bounded by the fixed
root system. In $\mathbb F_q$-coordinates
on $K$ the $q$-Frobenius is linear.

Once the lower heights are fixed,
the height-$h$ fixed-point equation
has the form $(1-\tau_h)z=b$, with
$\tau_h$ semilinear and $\tau_h^r=1$.
The order-$r$ identity gives
$(1+\tau_h+\cdots+\tau_h^{r-1})b=0$.
Galois descent identifies the
coordinate space with scalar
extension of its fixed space.
The additive trace is surjective
onto that fixed space, by choosing
a field element of trace one.
Thus the trace kernel equals
$\operatorname{im}(1-\tau_h)$,
also when the characteristic
divides $r$. A fixed linear
section gives one solution,
to which arbitrary fixed-space
coordinates may be added.
Iterating the heights yields
polynomial coordinates of bounded
degree. The order and trace
identities hold in restriction
of scalars over $\mathbb F_q$,
so this parametrization remains
surjective on the radical after
base change to the algebraic
closure.
[Semilinear Galois descent](https://openmaths.org/courses/AG-LTF/support/NOE-HYP--NOE-HYP-06.html)

On the torus of the simply
connected cover, the defining map
permutes the simple coroots and
applies $q$-Frobenius to their
coordinates. An orbit of length
$s$ is parametrized by one element
of $\mathbb F_{q^s}^\times$ and
its conjugates. These parameters
have at most three coordinates
over $\mathbb F_q$ and their
inverses have bounded-degree
denominators given by field
norms. Together the two radicals
and torus give a dense rational
parametrization of bounded degree.
The polynomial estimate on the
big cell bounds bad adjacent
pairings by $O_\Phi(1/q)$ as in
the split proof.

### Suzuki and small Ree fibres via their natural lines

For the Suzuki and small Ree groups,
respectively, the density of every
degree-$d$ automorphic positive fibre
is at most

$$
\frac{d-1}{q^2+1}+3d q^{-1/(2d)},\qquad
\frac{d-1}{q^3+1}+6d q^{-1/(2d)}.
$$

Their automorphisms are inner and
field actions. Use the standard
faithful natural matrices and
sample $A X(t) B$ with uniform
independent $A,B$ in the group.

In the Suzuki group take the
standard lower triangular $S(t,0)$,
where $q=2^{2m+1}$ and $\vartheta=2^{m+1}$.
Its extreme entry is $t^{2+\vartheta}$
at position $(4,1)$. The other nonconstant
entries use $t$, $t^\vartheta$ or
$t^{1+\vartheta}$. After field
exponents are inserted, jointly
rotate the $2d$ residues $e_i$ and
$e_i+m+1$ modulo the field degree.
Writing $u_i,v_i$ for the resulting
two powers of two, the leading
degree is $2u_i+v_i$, uniquely
at $(4,1)$, regardless of which
power is larger. The largest-gap
choice gives a total degree at most
$3d q^{1-1/(2d)}$.
[Suzuki natural matrices, Definition 4.2](https://webspace.maths.qmul.ac.uk/r.a.wilson/Aivazidis_Stefanos_PhD_280715.pdf#page=46)

For each adjacent pairing, the
column line is in the orbit of
the fourth coordinate line.
The uniform transformed $B$
sends it to a uniform point of
the Suzuki ovoid. The first
coordinate is nonzero at all
points except the fourth
coordinate line: the other points
are the first columns of $S(a,b)$
up to scaling. Thus the adjacent
pairing fails with probability
$1/(q^2+1)$.
[Suzuki ovoid](https://elib.uni-stuttgart.de/bitstream/11682/5125/1/Endversion.pdf#page=27)

For the small Ree group use the
upper triangular generator
$\alpha(t)$ in the natural
seven-dimensional model, where
$q=3^{2m+1}$ and $\vartheta=3^m$.
Its $(1,7)$ entry is
$t^{4\vartheta+2}$, and every
other entry has exponents
componentwise no larger in
$t,t^\vartheta$, with at least
one strict inequality. Thus
after rotating the $2d$ residues
$e_i,e_i+m$, the leading degree is
$2u_i+4v_i$, uniquely at $(1,7)$.
The total is at most
$6d q^{1-1/(2d)}$.
[Bäärnhielm, natural matrices and projective orbit](https://arxiv.org/abs/1206.0411)

Here the column is in the orbit
of the first coordinate line and
the pairing reads its seventh
coordinate. Under the preserved
antidiagonal bilinear form this
column orbit corresponds to the
row orbit consisting of the
first rows of the unipotent
subgroup and the seventh
coordinate line. The first
coordinate of the row is the
seventh coordinate of the
column. Hence exactly one of
the $q^3+1$ projective points
gives zero, yielding the stated
pairing probability.

In both families the leading
product is rank one unless some
adjacent pairing vanishes.
It lies outside the invertible
target line, so the scalar
polynomial root bound applies
as before.

### The large Ree bound from the Suzuki exterior square

The large Ree group also has a
field-size bound. For degree $d$
one obtains

$$
(d-1)\left(1-\frac{q^{10}}
{(q+1)(q^3+1)(q^6+1)}\right)
  +4d q^{-1/(2d)}.
$$

Use Wilson's natural $26$-dimensional
representation and its fundamental
Suzuki subgroup. The subgroup acts
in four copies of the natural
four-dimensional module and its
six-dimensional exterior square.
The four remaining basis vectors
are fixed by the displayed Suzuki
generators.
[Wilson, Section 5](https://webspace.maths.qmul.ac.uk/r.a.wilson/pubs_files/ReeF4alg.pdf#page=8)

Take the same Suzuki curve $S(t,0)$.
Write $U=t$ and $V=t^\vartheta$,
where $\vartheta=2^{m+1}$ for
$q=2^{2m+1}$. On the natural blocks
the dominant entry is $U^2V$.
On the exterior square the minors
have exponents componentwise
bounded by $(2,2)$, with $U^2V^2$
occurring only from the first two
columns to the last two rows.
Indeed that minor is
$0\cdot UV+VU^2V$, using the third
and fourth rows of the Suzuki
matrix. Checking the other
two-by-two minors gives strictly
smaller degrees after any assignment
of positive degrees to $U,V$.
Thus the leading coefficient on
the full module has rank one.
As in the Suzuki proof, rotate
the $2d$ field residues together,
giving total degree at most
$4d q^{1-1/(2d)}$.

In the exterior square block the
two extreme coordinate lines are
the lines of $w_{-2},w_2$ in
Wilson's notation. Indeed the
first and last exterior pairs
have torus weights $\beta^\vartheta$
and $\beta^{-\vartheta}$, which
identify these two coordinates
in the displayed torus action.
The corresponding row functional
is pairing with the opposite
coordinate under the invariant
polar form. Both lines are
generalized-octagon points:
the displayed Weyl permutations
move the line of $w_{-4}$ to
them. Each point has $q^{10}$
opposite points out of
$(q+1)(q^3+1)(q^6+1)$ points,
and opposition is exactly
nonzero polar pairing.
[Wilson, Sections 4, 6 and 7](https://webspace.maths.qmul.ac.uk/r.a.wilson/pubs_files/ReeF4alg.pdf)

The random factor therefore makes
each adjacent pairing nonzero with
that proportion, because the
automorphisms are inner and field
actions and preserve the point
orbit. As before the leading
product has rank one on a good
sample and the degree bounds the
projective target test. This gives
the stated estimate.

### A two-root line handles length-changing graph automorphisms

The remaining split cases are $B_2$ and
$F_4$ in characteristic two and $G_2$
in characteristic three. Their special
isogeny $\sigma$ exchanges the two root
lengths, sending a long-root parameter
$t$ to $t$ and a short-root parameter
$t$ to $t^p$. Its square is the prime
Frobenius, so the additional graph part
of a finite-group automorphism can
be taken to be either $1$ or $\sigma$.
[Special graph automorphisms](https://paperzz.com/doc/7130367/on-finitely-generated-profinite-groups--ii)
[Algebraic special isogenies](https://people.clas.ufl.edu/sin/files/extensions-of-simple-modules-for-special-algebraic-groups.pdf)

In the adjoint representation write
$L_\alpha$ for the quadratic leading
coefficient of a long root element.
It has rank one, with column $e_\alpha$
and row extracting the opposite-root
coordinate. For a short root $\beta$
write $H_\beta$ for its degree-$p$
leading coefficient. The degrees
are at most $p$: two roots in such
a string are separated by at most
$2\sqrt p$ short-root lengths, and
$\lfloor2\sqrt p\rfloor=p$ here.
Moreover $H_\beta$ takes some long
root vector to a nonzero long root
vector. In types $B_2,F_4$ use the
short root $e_1$ and the string from
$-e_1+e_2$ to $e_1+e_2$. In type
$G_2$ use the string starting at
the long simple root and adding
the short simple root three times.
In each case the negative step is
absent, so the top Chevalley root
coefficient is $\pm1$. The argument
then transports to any short root
by the Weyl group.

Fix one long root $\alpha$ and one
short root $\beta$. Use the curve

$$
X(t)=x_\alpha(t) g x_\beta(t)
$$

with a fixed element $g$ to be
chosen. The leading coefficient
before applying the graph action
is $L_\alpha\rho(g)H_\beta$; after
that action it is
$H_{\alpha^*}\rho(\sigma(g))L_{\beta^*}$,
where stars denote the exchanged
roots and $\rho$ is the adjoint
representation. Both coefficients
have rank at most one.

Choose $g$ so that the row of the
first coefficient is nonzero on
some long root vector, and the
column of the second has a nonzero
long-root component. Each condition
can be enforced by one nonvanishing
matrix coefficient. For the first,
start with a long-root input whose
image under $H_\beta$ is a long root
vector, and choose a Weyl element
moving that image to the line
detected by $L_\alpha$. For the
second, choose $\sigma(g)$ moving
the long-root output of $L_{\beta^*}$
to a long-root input on which
$H_{\alpha^*}$ has a nonzero long
output. This shows nonvanishing
over the algebraic closure, since
the special isogeny is surjective
there. On a dense root chart the
two conditions are nonzero Laurent
polynomials of bounded degree:
$\sigma$ acts on its root parameters
by fixed powers $1$ or $p$. Their
product is nonzero, so there is a
choice of $g$ in the finite simple
group for all sufficiently large $q$.
Smaller fields can be absorbed in
the bound.

For each resulting leading
coefficient, the column orbit spans
all long root vectors and their
group translates. For the first
coefficient the column itself is a
long root vector. For the second,
a nonzero long component can be
isolated in the linear span of the
torus orbit, since the torus weight
characters are distinct over the
algebraic closure. Weyl conjugation
then gives every long root vector.
The row of either coefficient is
nonzero on this orbit span. These
properties are preserved by inner
diagonal and field actions. Hence
every adjacent matrix coefficient
in the sampled curve $A X(t) B$
is a nonzero regular function of
the transformed random $B$, for
each fixed $A$. The bounded-degree
big-cell argument gives probability
$O(1/q)$ of a zero pairing.

For the parameter degrees, jointly
rotate the residues of the field
exponents and the shifted exponents
introduced by $\sigma$. There are
at most $2d$ residues, so the total
leading degree is at most
$(p+2)d q^{1-1/(2d)}$. Outside the
bad pairings the leading product
has rank one, outside the target
line. As before the scalar root
count gives a field-size bound
tending to zero. This completes
the field-size estimates in the
length-changing split cases.

### Uniform radical index for quartic covers

Combining the field-size estimates now
removes the restriction on the socle
families in the radical-index argument.
The classification gives alternating,
sporadic, and Lie-type simple factors.
Bors's rank theorem bounds alternating
degrees and classical ranks for a
dense automorphic fibre. The field
estimates above bound the field sizes
in all the Lie-type families, including
the ordinary and exceptional twists
and the split cases with length-changing
graph actions. The degree-at-most-four
nonconstancy result then bounds the
number of simple socle factors by
the disjoint coordinate count.
Consequently every finite group
with an ordinary positive fibre of
degree at most four and density
$\delta>0$ has solvable radical index
bounded solely by $\delta$.

In particular, a locally finite group
$G$ with a cover by $r$ ordinary
positive equations of degrees at most
four has a normal locally solvable
subgroup of index bounded in terms of
$r$. For each finite subgroup $F$
containing all the coefficients, the
cover restricts to $F$, so one fibre
there has density at least $1/r$.
Let $I$ be the resulting uniform
bound on $[F:\operatorname{Rad}(F)]$.

To pass to $G$, consider the compact
space $\{0,1\}^{G}$ of membership
functions. Impose the closed
conditions for a normal subgroup $N$,
the index bound $[G:N]\le I$, and
the requirement that $N\cap F_0$
is solvable for each finite subgroup
$F_0$ of $G$. The index condition
can be expressed for each tuple of
$I+1$ elements by requiring that
some pair have quotient in $N$.
Every finite set of these conditions
is supported in a finite subgroup
$F$ containing the coefficients.
There it is satisfied by
$\operatorname{Rad}(F)$, whose
intersections with the specified
finite subgroups are solvable.
Compactness gives the desired $N$.
A uniform derived-length bound is
a separate issue: even finite groups
of exponent four can have unbounded
derived length despite their full
quartic law.
[Burnside groups of exponent four](https://www.mathnet.ru/links/5818c7ba498a37c9156b147ba8f51da8/jsfu360.pdf)

### Dense shifted quartics bound Fitting height

Let $R$ be a finite soluble group
normal in an ambient group, and
suppose a coset of $R$ has a
positive fourth-power-one density
$\delta$. There is a passing
representative $a$ for which the
product of the fixed-point counts
on the odd-order $\langle R,a\rangle$-chief
factors inside $R$ is at most
$1/\delta$. In particular the
Fitting height of $R$ is bounded
in terms of $\delta$.

Use the same tree of extendable
lifts as in the shifted cube
argument. Sampling uniformly
among the retained children at
each step has expected product
of the retained fractions equal
to $\delta$. Choose one passing
leaf whose product is at least
$\delta$. On a chief factor $V$
the retained fraction is at most
the reciprocal of the image
order of $I+\alpha+\alpha^2+\alpha^3$,
where $\alpha$ is conjugation by
the chosen representative.
On an odd-order factor the
image is exactly the fixed
space, since division by four
is possible. The product bound
follows.

Intersecting and projecting the
chief series into any $a$-invariant
elementary abelian odd-order section
gives a filtration by subquotients
of the same odd chief factors.
Fixed points are exact for the
coprime action on these modules, so
the product bound gives at most
$1/\delta$ fixed points on the
section. If conjugation by $a$
has order two or four, Khukhro's
prime-power-order theorem bounds
the Fitting height. If the
action is trivial, the odd part
of $|R|$ is at most $1/\delta$,
so the core of a Sylow two-subgroup
has bounded index, which gives
the same conclusion.
[Khukhro, Corollary 1.3](https://arxiv.org/abs/1501.02071)

For a finite group with a cover by
$r$ true shifted fourth-power
equations, restrict the cover to
its soluble radical and translate
the variable separately in each
equation. Some shifted coset of
the radical has fourth-power-one
density at least $1/r$. Thus its
Fitting height is bounded, in
addition to the earlier index
bound. The compactness argument
for locally finite groups then
gives a bounded-index normal
subgroup all of whose finite
subgroups have bounded Fitting
height. For general intervening
coefficients the fibre operators
need not be norms of one
automorphism; this argument
uses the shifted-power form.

### The odd-primary Fitting sections can be removed uniformly

In a finite group $F$ covered by $r$
true shifted fourth-power equations,
let $R$ be its solvable radical.
All odd Sylow factors of all Fitting
layers of $R$ have derived length
bounded solely by $r$.

Choose a coset of $R$ with passing
density at least $1/r$ and use the
same passing representative $a$
from the chief-factor count. Choose
the chief series inside $R$ to
refine its Fitting series and the
Sylow factors of those nilpotent
layers. All these factors are
characteristic at the appropriate
level and are invariant under $a$.
For any odd Sylow factor $P$, the
automorphism induced by $a$ has
order dividing four. Its fixed-point
count on $P$ is the product of those
on the selected chief factors
inside that section by coprime
lifting, so it is at most $r$.

If the induced automorphism has
order four, the almost regular
automorphism theorem gives a
bounded-index subgroup with a
normal series of two bounded-class
nilpotent factors. As $P$ is
solvable, the bounded index also
bounds the derived length of the
remaining finite quotient. Thus
the derived length of $P$ is
bounded in terms of $r$.
[Makarenko–Khukhro, automorphisms of order four with few fixed points](https://geodesic.mathdoc.fr/item/AL_2006_45_5_a3/)

If the action is an involution
$\alpha$, the map
$x\mapsto x^{-1}\alpha(x)$ has
fibres of size $|C_P(\alpha)|$ and
its image consists of inverted
elements. Thus an automorphism
inverts at least a fraction
$1/r$ of $P$, and Bors's inversion
theorem bounds its derived length.
For trivial action $|P|\le r$
already gives the bound.
[Bors, Theorem 1.1.3(1)](https://arxiv.org/abs/1601.04311)

This gives a positive-polynomial
reduction to the 2-primary sections
in the locally finite case. Use the
fixed orbit polynomial $Q$ built
from the full cover, which maps
every invariant subgroup to its
derived subgroup after projection
to an invariant section. In each
finite subgroup containing the
coefficients, first use the uniformly
bounded factorial power to enter
its radical. Its Fitting height is
uniformly bounded. In a Fitting
layer, applying $Q$ a bounded
number of times removes the entire
odd Hall factor, because that
factor is the direct product of
the odd Sylow factors of bounded
derived length. The resulting
value belongs to the preimage
of the Sylow two-subgroup of
that layer.

For example, if those remaining
2-primary factors have uniformly
bounded exponent, a single common
power followed by the bounded
iterate of $Q$ descends one full
Fitting layer. Iterating through
the height then gives an ordinary
positive identity on the whole
locally finite group, with
coefficients chosen once from
the cover. Without the exponent
condition, the remaining task
is to descend the 2-primary
sections by a uniform positive
polynomial.

### The norm on the Frattini layers of the 2-primary sections

Let $P$ be a Sylow two-subgroup of a Fitting layer of $R$.
Write $P_0=P$ and $P_{j+1}=\Phi(P_j)$. These terms are
characteristic in $P$, so their preimages can be inserted in the
normal series used for the passing-leaf count. Keep each elementary
abelian layer $V_j=P_j/P_{j+1}$ intact in that count, and refine the
odd Sylow factors into odd chief factors. This selects one passing
representative $a$ for the entire series, across all Fitting layers.

On $V_j$ write $D_j=\alpha_j-I$, where $\alpha_j$ is conjugation
by $a$. Over the field of two elements, $D_j^4=0$ and the quartic
norm is $D_j^3$. At the leaf corresponding to $a$, a retained
child represented by $av$ has fourth power trivial modulo the lower
term, so $D_j^3v=0$. The retained fraction is at most
$2^{-\operatorname{rank}D_j^3}$. This uses the entire Frattini layer
at once and therefore detects Jordan blocks that a chief refinement
could split. The same product estimate then gives
$$
  2^{\sum_j \operatorname{rank}D_j^3}
  \prod_{W\text{ odd chief}} |C_W$a$| \le 1/\delta,
$$
where the sum includes the Frattini layers of every Sylow two-section
and $\delta$ is the passing density. In particular at most
$\lfloor\log_2 r\rfloor$ layers can contain a length-four block when
$\delta\ge 1/r$. The estimate leaves the number of smaller blocks
unrestricted. The next step is to determine whether the ubiquitous
identity $D_j^3=0$ on the other layers can give a descent uniform in
Frattini depth.

### Quotienting by squares of the elements that pass the quartic test

For a finite group \(F\), let
\(T(F)=\langle g^2 : g\in F,\ g^4=1\rangle\). This is characteristic.
A cover by \(r\) shifted quartics projects to a cover by \(r\) shifted
squares on \(F/T(F)\). In particular the identity automorphism of
the quotient inverts at least \(1/r\) of its elements. Bors's inversion
theorem gives uniform bounds \(I(r)\) and \(d(r)\) on the index and
derived length of its solvable radical.
[Bors, Theorem 1.1.3(1)](https://arxiv.org/abs/1601.04311)

Thus a uniform bound \(e\) on the exponent of \(T(F)\) is sufficient
for positive-polynomial descent, even when \(F\) itself has unbounded
derived length. First raise the input to \(I(r)!\) to enter the
preimage of the radical. Apply \(d(r)\) iterates of the fixed
cover polynomial \(Q\) to reach \(T(F)\), then raise to \(e\).
This works in a locally finite group whenever the bound on
\(T(F)\) holds for each finite subgroup containing the fixed
coefficients.

For a finite powerful 2-group \(P\), \(T(P)\) lies in
\(\Omega_1(P^2)\), which is elementary abelian by
Fernández-Alcober's theorem. For an internal shifted-quartic
cover of such a group there is also a direct and stronger
ordinary power bound. The set of elements of order dividing four
has size \(|P:P^4|\) by the powerful-group counting theorem.
Since \(r\) translates of this set cover \(P\), one has \(|P^4|\le r\).
Every element's fourth power therefore has order dividing
\(2^{\lfloor\log_2 r\rfloor}\). The same counting argument
needs just density at least \(1/r\) of fourth-power-one
elements in \(P\) itself.
[Fernández-Alcober, Theorems 1 and 4](https://arxiv.org/pdf/1108.0521)

For an external passing coset \(Pj\) with \(j^4=1\) and \(j^2\in P\),
there is a different bound for powerful \(P\). Put \(N=\Omega_1(P)\).
In \(P/N\) the induced action \(\theta\) of \(j\) is involutory,
since \(j^2\in N\). For each passing \(xj\), the image of
\(x\theta(x)\) is an involution or one. Pass further to
\(P/K\) with \(K/N=\Omega_1(P/N)\). The involution subgroups
in these two quotients both have exponent at most four, since
\(P\) and \(P/N\) are powerful. Thus \(K\) has exponent dividing
sixteen. The induced action on \(P/K\) inverts a fraction at least
the original passing density \(\delta\), by equal fibre sizes.
Bors gives a derived-length bound \(d(\delta)\) on \(P/K\)
because \(P/K\) is solvable. This extends the earlier near-full
descent under \(j^2\in P\) to arbitrary positive density, using
more iterates of \(Q\): \(Q^{\circ d(\delta)}(x)^{16}\) descends
through a covered normal section of this kind.

Finally, vanishing quartic norms on all Frattini layers do not
bound either the exponent or the depth of a covered 2-group.
For the earlier dihedral cover, a passing representative is the
reflection \(s\). Its action on the first Frattini quotient is
trivial because it is inner, and every later Frattini quotient
is cyclic of order two. All the linear norms vanish as the
rotation order grows without bound. Here the square subgroup
under the quartic test is at most the central subgroup of order
two: reflections contribute trivial squares, and rotations of
order four contribute only the unique rotation involution.
This illustrates the distinction between the linear norm bound
and the subgroup generated by the actual squares.

### The subgroup generated by passing squares can have unbounded exponent

The preceding sufficient exponent condition fails even for eight
shifts. Take the dihedral group \(D_n\) with rotation order \(2^n\)
and reflection \(s\), and form \(F_n=(D_n\times D_n)\rtimes\langle t\rangle\),
where the involution \(t\) swaps the coordinates. The four shifts
\(b\in\{1,s\}\times\{1,s\}\) cover the base by \((xb)^2=1\),
using the dihedral cover in each coordinate. On the other coset
write \(x=yt\) with \(y\) in the base and use the four shifts \(tb\).
Then \(x(tb)=yb\). All eight equations are in particular shifted
quartics.

For any involution \(u\in D_n\), the element \((u,1)t\)
has square \((u,u)\) and fourth power one. The diagonal copies of
two reflections generating \(D_n\) thus lie in \(T(F_n)\).
Their product is a diagonal rotation of order \(2^n\).
The exponent of \(T(F_n)\) is therefore unbounded. The entire
family is solvable of derived length at most three, since its
base is metabelian and its top quotient is cyclic. Further
descent via \(T(F)\) could use bounded derived length, or a
combination of a bounded number of derived steps and a power.

### A dense set of squares centralizing a fixed power subgroup suffices

One can discard many of the generators of \(T(F)\) while keeping
enough of the quotient's involutions for the inversion theorem.
Fix an integer \(m\ge1\) and write \(F^m\) for the characteristic
subgroup generated by \(m\)-th powers. Suppose that at least
\(\delta|F|\) elements satisfy
\[
  x^4=1,\qquad x^2\in C_F(F^m).
\]
Set \(C=C_F(F^m)\). The quotient \(F/C\) has at least a fraction
\(\delta\) of elements of order dividing two, by the equal sizes of
the quotient fibres. Bors's inversion theorem bounds the index of
its radical by \(I(\delta)\) and its derived length by \(d(\delta)\).
In a finite group with a shifted-quartic cover, first raise to
\(I(\delta)!\), then apply the cover operator \(Q\)
\(d(\delta)\) times to enter \(C\).
[Bors, Theorem 1.1.3(1)](https://arxiv.org/abs/1601.04311)

For each \(y\in C\), the power \(y^m\) lies in \(C\cap F^m\),
which is central in \(C\) and hence abelian. This intersection
is characteristic in \(F\), so one further use of \(Q\) gives one.
The resulting positive polynomial is uniform in \(m,\delta\)
and the marked cover. The same argument applies when the chosen
finite subgroups containing the coefficients satisfy a uniform
pair of bounds \(m,\delta\).

For example, it suffices that at least \(\delta |F|\) fourth-power-one
elements have squares with at most \(k\) conjugates each. Every
\(k!\)-th power fixes every member of any such conjugacy class
under conjugation, so take \(m=k!\). The criterion only needs a
positive proportion of squares with the stated property, even if
the subgroup generated by all passing squares has large exponent.

### The subgroup generated by passing squares can have unbounded derived length

Take the finite free Burnside groups \(B(d,4)\), whose derived
length grows with \(d\). Their single unshifted quartic is a full
cover, and \(T(B(d,4))=B(d,4)^2\), the subgroup generated by squares.
The quotient by this subgroup has exponent two and is abelian,
so the derived lengths of these square subgroups also grow
without bound.
[Mazurov, free Burnside groups of exponent four](https://www.mathnet.ru/links/5818c7ba498a37c9156b147ba8f51da8/jsfu360.pdf)

Taking the direct product with \(F_n\) from the eight-shift
wreath family gives fixed eight-shift covers where \(T\) has both
unbounded exponent and unbounded derived length. Indeed \(T\) of
the product is the product of the two \(T\) subgroups, as each
individual generator embeds along its coordinate. A bound on the
exponent of a fixed derived term is still possible for this family.
After three derived steps only the exponent-four factor remains.

### Two shifts need not give a dense set of squares centralizing a fixed power subgroup

Let \(A_n=(\mathbb Z/2^n\mathbb Z)^3\), written additively, and
let \(F_n=A_n\rtimes\langle j\rangle\) with \(j\) of order four.
On the first coordinate \(j\) acts by \(-1\), and on the
other two it acts by the quarter turn \((y,z)\mapsto(-z,y)\).
Write this action as \(\alpha\). For \(i=1,3\) the norm
\(I+\alpha^i+\alpha^{2i}+\alpha^{3i}\) is zero on \(A_n\).
Hence every element of each odd \(j\)-coset has fourth power
one. The two shifts \(1,j\) give a quartic cover, because right
multiplication by \(j\) exchanges even and odd cosets.

Fix a positive integer \(m\). The power subgroup \(F_n^m\)
contains \(m A_n\). The square of any element of either odd
coset induces \(\alpha^2\) by conjugation on \(A_n\), since its
coset is \(A_n j^2\). This action negates the last two
coordinates. For \(2^n\nmid 2m\), that square does not centralize
\(m A_n\). Thus neither odd coset contributes a square to the
centralizer criterion at this fixed \(m\).

In either even coset, the first coordinate of the fourth power
is four times the first coordinate of the input, since
\(\alpha^2\) acts trivially on that coordinate. For \(n\ge2\),
at most a fraction \(4/2^n\) of either even coset therefore
passes. It follows that, for fixed \(m\), the proportion of all
elements of \(F_n\) satisfying both \(x^4=1\) and
\(x^2\in C_{F_n}(F_n^m)\) is at most \(2^{1-n}\) for all
sufficiently large \(n\).

The centralizer criterion is therefore sufficient but not
forced by even a two-shift quartic cover. These examples are
metabelian and already descend through two uses of \(Q\);
the obstruction is in the choice of the normal subgroup
through which to descend. The derived-term criterion for
\(T(F)\) can still handle both this family and the wreath
and Burnside product.

### The derived depth needed for the passing-square subgroup grows with the cover size

For a finite involution-generated group \(G\), write
\(W(G)=(G\times G)\rtimes\langle t\rangle\) with the coordinates
swapped by \(t\). This group is again involution-generated. The
first coordinate projection maps \(W(G)'\), which lies in the
base, onto \(G\). Indeed the commutators with \(t\) include
\((g,g^{-1})\) for each \(g\in G\). As surjections preserve
derived subgroups, \(W(G)^{(d+1)}\) projects onto \(G^{(d)}\).

If \(G\) has a shifted-square cover with \(r\) shifts \(b\),
then \(W(G)\) has a shifted-square cover with \(2r^2\) shifts.
Use the \(r^2\) coordinatewise shifts for the base and prepend
\(t\) to each for the other coset. It also has a shifted-quartic
cover with only \(2r\) shifts: for \(x=(g,h)t\) use the shift
\((b,1)\). The resulting element is \((g,hb)t\), whose fourth
power is one if \((ghb)^2=1\), because \(ghb\) and \(hbg\)
are conjugate. For \(x\) in the base use \(t(b,1)\).
Finally \(T(W(G))\) contains the diagonal copy of \(G\), by
squaring \((u,1)t\) for each involution \(u\in G\).

Start with \(G_0=D_n\) and set \(G_{k+1}=W(G_k)\). The
square cover sizes satisfy \(r_0=2\) and \(r_{k+1}=2r_k^2\),
so \(r_k=2^{2^{k+1}-1}\). The subgroup \(G_k^{(k+1)}\)
has a quotient isomorphic to \(D_n'\), by composing the
coordinate projections, and therefore has exponent at least
\(2^{n-1}\). In \(W(G_k)\), which admits a quartic cover
with \(2^{2^{k+1}}\) shifts, \(T(W(G_k))^{(k+1)}\) contains
the diagonal copy of \(G_k^{(k+1)}\).
For each \(k\) this exponent grows without bound as \(n\)
increases. Thus any derived-depth bound in the criterion
must depend on the number of shifts, even if the allowed
exponent is itself permitted to depend on that number.

### Large cyclic coordinates force a dense involution fibre in a monomial action

Let \(F\) have a normal abelian subgroup
\(A=(\mathbb Z/2^n\mathbb Z)^l\), with the conjugation action on
\(A\) given by monomial matrices over \(\mathbb Z/2^n\mathbb Z\).
Thus the action permutes the cyclic coordinates and multiplies
each by a unit. Write \(H\) for the permutation image.
If a fraction \(\delta\) of \(F\) has fourth power one, then
\(H\) has a fraction at least \(\delta-2^{-n}\) of elements
with square one.

To prove this, fix a coset \(Ag\). If its image in \(F/A\)
has order exceeding four or order not dividing four, its
passing fraction is zero. Otherwise \(g^4\in A\), and the
action \(\alpha\) of \(g\) on \(A\) satisfies \(\alpha^4=I\).
The fourth-power map on the coset is affine with linear part
\(I+\alpha+\alpha^2+\alpha^3\). If the coordinate permutation
does not square to one, it must have a four-cycle. For an
output coordinate on that cycle the four terms use distinct
input coordinates with unit coefficients. Its projection
therefore surjects onto \(\mathbb Z/2^n\mathbb Z\). The fibre
over the required output has relative size at most \(2^{-n}\),
including when the fibre is empty. Averaging over the cosets
with noninvolutory permutation image proves the claimed bound.

For a cover by \(r\) shifts, \(\delta\ge1/r\) because all
the translated fibres have the same size. If \(2^n\ge2r\),
Bors bounds the index and derived length of the radical of
\(H\) in terms of \(r\). The diagonal kernel in the monomial
image is abelian. If also \(C_F(A)=A\), the action is faithful
on \(F/A\), so the kernel of \(F\to H\) has derived length
at most two. The preimage of the radical of \(H\) then has
bounded index and bounded derived length, uniformly even
when the number of cyclic coordinates grows. This gives
uniform positive descent using the cover operator \(Q\).
[Bors, Theorem 1.1.3(1)](https://arxiv.org/abs/1601.04311)

For finite 2-groups the proposed bounded-exponent derived-term
criterion on \(T(F)\) is equivalent, up to changing the depth,
to one on \(F\) itself. The earlier quadratic quotient argument
bounds the derived length of \(F/T(F)\) by \(d(r)\), since this
quotient is solvable. Thus \(F^{(d(r)+k)}\le T(F)^{(k)}\),
whereas \(T(F)^{(k)}\le F^{(k)}\). The monomial result
directly controls the derived length of \(F\) in its range.

The monomial hypothesis cannot be replaced in the norm-image
argument by requiring only that an action have order four even
after reduction modulo two. For example let \(A\) be the kernel
of the coordinate sum on \((\mathbb Z/2^n\mathbb Z)^4\), and
let \(\alpha\) cyclically permute the ambient coordinates.
The subgroup \(A\) is free of rank three over
\(\mathbb Z/2^n\mathbb Z\). The quartic norm on it is zero,
because the ambient norm places the coordinate sum in each
of the four positions. Nevertheless \(\alpha^2\) moves
\(e_1-e_2\) even in \(A/2A\), so the reduced action has exact
order four. It has a length-three block there. Thus for
general abelian sections a norm bound does not by itself
count the elements whose reduced action is involutory.

### Characteristic-zero lifts extend the monomial argument

Suppose \(F\) is a finite 2-group, \(A\) is a normal abelian
subgroup isomorphic to \((\mathbb Z/2^n\mathbb Z)^l\), and the
action of \(P=F/A\) on \(A\) is faithful. Assume first that the
action lifts to a representation of \(P\) on a free
\(\mathbb Z_2\)-lattice \(L\) of rank \(l\), where \(\mathbb Z_2\)
denotes the 2-adic integers. The lift is faithful because its
reduction on \(A\) is faithful. Over an algebraic closure of
\(\mathbb Q_2\), each irreducible constituent is monomial,
since finite 2-groups are supersolvable. In a combined
monomial basis let \(H\) be the permutation image of \(P\).
The kernel of \(P\to H\) is diagonal and abelian.
[Monomial characters of supersolvable groups](https://www.cambridge.org/core/books/abs/groups-st-andrews-2013/certain-monomial-characters-and-their-normal-constituents/9231554BBC7E188D12986227F33933E4)

For a coset \(Ag\) that can pass the quartic test, the image
\(p\) of \(g\) in \(P\) satisfies \(p^4=1\). If its image in
\(H\) does not square to one, a four-cycle in the monomial
basis has scalar product one, since \(p^4=1\), and thus a
fixed eigenvector. The fixed space over \(\mathbb Q_2\) is
also nonzero, because extending the scalar field preserves
the rank of \(p-I\). Choose a primitive fixed vector in
\(L\) by scaling a nonzero fixed vector by a power of two.
The quartic norm maps it to four times itself. Consequently
the norm image in \(A\) has at least \(2^{n-2}\) elements
when \(n\ge2\), and the passing fraction in this coset is
at most \(2^{2-n}\). This estimate uses no comparison of
the original lattice with the monomial basis.

As before, a cover by \(r\) shifts gives density at least
\(1/r\) of passing fourth powers in \(F\). If \(2^{n-2}\ge 2r\),
the involution density in \(H\) is at least \(1/(2r)\).
Bors bounds its derived length, since \(H\) is a 2-group.
The extension from \(H\) to \(F\) costs at most two further
derived steps, for the diagonal kernel and \(A\). Thus the
cover operator gives uniform descent even when the action
on \(A\) has no monomial basis over \(\mathbb Z/2^n\mathbb Z\).
[Bors, Theorem 1.1.3(1)](https://arxiv.org/abs/1601.04311)

One can omit a given lift when \(n\) is large compared to
\(\log_2|P|\). More precisely, put \(v=\log_2|P|\) and
assume \(n>2v\). Lift the matrices initially as invertible
2-adic matrices \(A_g\) with multiplicative defect
\(E(g,h)=A_g A_h A_{gh}^{-1}-I\) divisible by \(2^n\).
If all current defects are divisible by \(2^a\), associativity
gives
\[
E(g,h)+E(gh,k)-A_g E(h,k)A_g^{-1}-E(g,hk)\equiv0
 \pmod{2^{2a}}.
\]
Set \(B(g)=|P|^{-1}\sum_k E(g,k)\), which is divisible by
\(2^{a-v}\). Averaging the congruence over \(k\) gives
\(E(g,h)\equiv B(g)+A_gB(h)A_g^{-1}-B(gh)\) modulo
\(2^{2a-v}\). Replacing \(A_g\) by \((I-B(g))A_g\)
therefore raises the defect divisibility to \(2^{2(a-v)}\),
as can be seen by expanding the new product to first
order in \(B\). Since \(a>2v\), iteration converges to
a representation agreeing with the original action
modulo \(2^{n-v}\).

Apply the lift argument at precision \(n-v\), using the
leading quotient of \(A\) of exponent \(2^{n-v}\). If
\(2^{n-v-2}\ge 2r\), the permutation image still has
uniformly bounded derived length. The resulting lift need
not be faithful, but its kernel lies in the kernel of the
action modulo \(2^{n-v}\). Inside the original faithful
action, the latter kernel consists of matrices congruent
to \(I\) modulo \(2^{n-v}\). These commute modulo \(2^n\),
since \(2(n-v)\ge n\). Thus this adds at most one more
abelian layer to the derived-length bound for \(F\).

### Cyclic lifts round a quartic cover on abelian cosets

Let \(A\) be a normal homocyclic abelian 2-subgroup of exponent
\(2^n\) in a finite group \(F\), with \(n\ge4\). For any coset
\(Ag\) containing an element with fourth power one, write
\(\alpha\) for the action of \(g\) on \(A\). Since \(g^4\in A\),
we have \(\alpha^4=I\). Lift \(\alpha\) to an invertible
2-adic matrix \(U\) and put \(E=U^4-I\). The matrix
\[
V=U\sum_{k\ge0}\binom{-1/4}{k}E^k
\]
is integral, satisfies \(V^4=I\), and agrees with \(U\) modulo
\(2^{n-2}\). In fact each summand with \(k\ge1\) is divisible
by \(2^{nk-2k-v_2(k!)}\), since the numerator of the binomial
coefficient is a product of odd integers before division by
\(4^k k!\). These valuations tend to infinity and are at least
\(n-2\). The usual formal binomial identity applies to the
convergent series in \(E\), which commutes with \(U\).
This construction only lifts one cyclic action at a time.

If \(V\) fixes a nonzero vector over \(\mathbb Q_2\), take a
primitive integral fixed vector. Its image under the quartic
norm is four times itself. Modulo \(2^{n-2}\), this guarantees
at least \(2^{n-4}\) elements in the norm image. The affine
fourth-power map on \(Ag\) then has passing fraction at most
\(2^{4-n}\). If \(V\) has no fixed vector, its quartic norm
is zero by \((V-I)(I+V+V^2+V^3)=0\). The original norm
image in \(A\) lies in \(A[4]=\{a\in A:a^4=1\}\). Because
the affine map has some passing point in that coset, all its
values lie in \(A[4]\). In particular all elements of the
coset have sixteenth power one.

Suppose \(F\) is covered by \(r\) shifts and \(2^{n-4}>r\).
Restrict the cover to any coset of \(A\). Each shift maps it
bijectively to another such coset. The shifts whose images
have no passing point or have a lift with a fixed vector
can cover at most \(r2^{4-n}<1\) of the input coset.
Hence some shift sends the entire coset to a coset whose
fourth powers lie in \(A[4]\).

Equivalently, on \(F/A[4]\) the same shifts give a cover
in which, for every coset of the image of \(A\), some one
shift works on that whole coset. No bound on the size of the
acting quotient is needed. The actions of these successful
shifts admit individual fixed-point-free lifts. Turning
that cosetwise information into a uniform bound on the
derived terms of the acting quotient is still required.

### The bound extends from permuted cyclic coordinates to permuted rank-two blocks

Let \(F\) be a finite 2-group with a normal homocyclic abelian
subgroup \(A\) of exponent \(2^n\). Assume \(P=F/A\) acts
faithfully on \(A\) and permutes a fixed direct-sum decomposition
of \(A\) into free \(\mathbb Z/2^n\mathbb Z\)-modules of rank one
or two. The action within each block can be an arbitrary
invertible matrix. No common characteristic-zero lift is needed.

For a coset \(Ag\) that has a passing fourth power, choose the
initial lift \(U\) of the action \(p\) of \(g\) to have the same
block permutation. Since \(p^4=1\), the block permutation has
order dividing four, so \(U^4-I\) is block diagonal. The cyclic
lift \(V\) from the preceding argument has the same block
permutation and has order dividing four. If \(V\) has a fixed
vector, the passing fraction in the coset is at most \(2^{4-n}\).

Otherwise \(V\) cannot permute four blocks in a cycle. On such
a cycle the sum of the four successive images of any nonzero
vector supported on one block would be a nonzero fixed vector.
For each two-cycle, \(V^2\) must act as \(-I\) on both blocks.
Indeed, a \(V^2\)-fixed vector on one block would give a
\(V\)-fixed vector by adding its translate on the other block.
The involution \(V^2\) is diagonalizable over \(\mathbb Q_2\),
so absence of its \(+1\) eigenspace forces \(-I\).
On a fixed block of rank at most two, the only possibilities
for a fixed-point-free action of order dividing four are
\(-I\) or, in rank two, a matrix with minimal polynomial
\(X^2+1\). This polynomial is irreducible over \(\mathbb Q_2\).
Thus \(V^2\) is scalar on every block.

Reduce the original action modulo \(2^{n-2}\), and then
quotient its image by the subgroup of block scalars, intersected
with that image. This is a normal abelian subgroup because
block permutations merely permute the scalars. Call the resulting
quotient \(H\). The action of every \(p\) that admits a fixed-point-free
lift as above has square one in \(H\). Projection preserves the
uniform distribution, so the involution density in \(H\) is at
least \(\delta-2^{4-n}\), where \(\delta\) is the passing
density in \(F\). If the cover uses \(r\) shifts and
\(2^{n-4}\ge2r\), this is at least \(1/(2r)\).

Bors bounds the derived length of the 2-group \(H\).
The kernel of the reduction from the faithful action of \(P\)
modulo \(2^n\) to its action modulo \(2^{n-2}\) is abelian,
since matrices congruent to \(I\) modulo \(2^{n-2}\) commute
modulo \(2^n\) when \(n\ge4\). Adding this kernel, the block
scalars and \(A\) costs at most three derived steps. Thus \(F\)
has uniformly bounded derived length in this case, and the
cover operator yields uniform positive descent. The rank-three
augmentation example explains the rank restriction in the
scalar-square step: it mixes \(-1\) with the roots of \(X^2+1\).
[Bors, Theorem 1.1.3(1)](https://arxiv.org/abs/1601.04311)

For comparison, rounding to whole abelian cosets at an exponent
depending on \(r\) follows directly from fibre sizes and does
not need a lift. On each coset of any normal abelian \(A\), some
test hits at least \(1/r\) of the inputs, so its affine linear
part has image of order at most \(r\). All its values satisfy
the same equation modulo \(A[r!]\). The cyclic lift supplies
the sharper exponent four for sufficiently large homocyclic
sections and, crucially here, identifies fixed-point-free
actions on the successful cosets.

The same bound works with a fixed invariant filtration of length
\(h\) whose successive quotients are free and have such permuted
rank-one or rank-two blocks. Choose a basis adapted to the
filtration and lift the action in block upper triangular form
with the specified permutations on the diagonal layers. The
cyclic correction preserves this form. A fixed vector on any
rational layer would imply one on the whole space, since
averaging over the cyclic group is a projector onto fixed
points and makes taking fixed points exact. Therefore a
fixed-point-free lift has scalar square on every block of
every layer after reduction.

Map the reduced action to the product of its layer actions
modulo block scalars. A passing element from a coset with a
fixed-point-free lift maps to an involution in this product
simultaneously on every layer. The same density bound applies
to the image. Besides the previous abelian kernels, the
kernel now has a subgroup acting trivially on every layer.
These matrices are unitriangular in the chosen filtration.
A commutator of matrices strictly above the diagonal by at
least \(a\) and \(b\) steps is strictly above it by at least
\(a+b\) steps. Thus that subgroup has derived length at most
\(\lceil\log_2 h\rceil\). This gives a uniform bound when \(h\)
is bounded, allowing nonsplit extensions between the free
layers.

For instance, the rank-three augmentation module for the cyclic
quarter turn has the invariant primitive line generated by
\((1,-1,1,-1)\). Its quotient is free of rank two. The square
is scalar on each of these layers, even though it is not scalar
on the whole augmentation module.

### Shifts acting trivially modulo two control the congruence kernel

A two-shift cover need not force the preceding filtration.
Let \(A=(\mathbb Z/2^n\mathbb Z)^l\), where \(n\ge3\) and
\(l\ge3\), and let \(K=\{I+2^{n-1}X:X\in M_l(\mathbb F_2)\}\).
Set \(F=A\rtimes(K\times\langle -I\rangle)\), with the product
acting by these matrices. All elements of each affine coset
with action \(-k\), for \(k\in K\), have fourth power one:
\((-k)^2=I\) and its quartic norm is zero. The shifts \(1,-I\)
therefore cover \(F\). Any nonzero invariant free direct summand
of \(A\) reduces to a subspace invariant under every \(X\).
Indeed, for \(w\) in the summand, its displacement is
\(2^{n-1}Xw\), and the intersection of the summand with
\(2^{n-1}A\) is its own \(2^{n-1}\)-multiple. Thus this reduction
is the entire space. There is also no nontrivial permuted
decomposition into free summands: the action is trivial modulo
two and so must fix each summand in any such decomposition.
This group has no filtration of the required kind. It is
metabelian because its acting quotient is abelian.

More generally, suppose \(F\) has a normal homocyclic abelian
2-subgroup \(A\) of exponent \(2^n\), with faithful action of
\(P=F/A\), and is covered by \(r\) shifted quartics. Assume each
shift acts trivially on \(A\) modulo two. Let \(K\) be the
kernel of reduction modulo two in \(P\). Then \(P/K\) has
exponent dividing four: every \(p\) becomes an element
with fourth power one after multiplying by a shift, and
the shift does not change its image in \(P/K\).

Write \(\ell=\lfloor\log_2 r\rfloor\), and first assume
\(n\ge2\ell+2\). For any coset \(Ag\) with action in \(K\),
some shift hits at least \(1/r\) of the inputs in \(Ag\).
Its image coset has action \(\alpha=I+2B\) and a quartic
norm image of order at most \(r\), by the affine fibre formula.
Its norm factors as \((I+\alpha)(I+\alpha^2)\), with
\[
I+\alpha^2 = 2(I+2B+2B^2).
\]
Since the second factor on the right is invertible, the norm
image is \(2(I+\alpha)A\). This image has exponent dividing
\(2^\ell\), so \(\alpha\equiv -I\bmod 2^{n-\ell-1}\).

Let \(K_0\) be the kernel of reduction modulo \(2^{n-\ell-1}\)
in \(P\). The previous conclusion covers \(K\) by at most
\(r\) cosets of \(K_0\), one for each possible shift. Since
\(2(n-\ell-1)\ge n\), \(K_0\) is abelian. A fourth power in
\(F\) projects to \(K\), and the following \(r!\)-th power
projects to \(K_0\). Its preimage in \(F\) is metabelian.
Consequently \(Q^{\circ2}(x^{4r!})=1\), where \(Q\) is the
cover operator.

For \(n<2\ell+2\) use \(K\) directly. Commutators of congruence
matrices at depths \(a,b\) lie at depth at least \(a+b\).
Thus the derived length of the kernel of reduction modulo
two is bounded by the number of doublings of depth one
needed to reach \(n\), solely in terms of \(r\) in this range.
The fourth power followed by the corresponding bounded
iterate of \(Q\) again gives uniform descent. This argument
imposes no rank bound or invariant filtration on \(A\).
It uses only the trivial action of the shifts modulo two.

### A bounded inverse for the squared action controls the congruence kernel

Let \(A\) be a normal homocyclic abelian 2-subgroup of exponent
\(2^n\) in a finite group \(F\), with faithful action of \(P=F/A\).
Suppose \(F\) is covered by \(r\) shifted quartics. Fix a
precision \(j\ge1\) with \(j\le n\), and let \(K_j\) be the
kernel of reduction modulo \(2^j\) in \(P\).
For each shift action \(s\), suppose at least one of the
following holds on \(A/2^jA\):
\[
\begin{gathered}
 I+s+s^2+s^3\ne0,\\
 2^{j-1}(A/2^jA)\ \subseteq\ (I+s^2)(A/2^jA).
\end{gathered}
\]
Then the preimage of \(K_j\) in \(F\) has uniform positive
descent using \(Q\), with bounds depending only on \(j,r\).

To see this, write \(\ell=\lfloor\log_2r\rfloor\) and
assume \(n\ge\max(\ell+2j-1,2\ell+2j-2)\).
Take an input coset \(Ag\) whose action lies in \(K_j\).
Some shift hits at least \(1/r\) of the inputs in that
coset. Its image has action \(\alpha\equiv s\bmod 2^j\)
and quartic norm image of order at most \(r\).
If the first condition holds, a nonzero entry of the norm
modulo \(2^j\) gives an image of size at least \(2^{n-j+1}>r\),
a contradiction. The chosen shift therefore satisfies the
second condition. It gives the same inclusion for
\(I+\alpha^2\) at full precision: lift a solution for each
basis vector to obtain
\[
  (I+\alpha^2)Y=2^{j-1}(I+2Z)
\]
for some matrices \(Y,Z\), and \(I+2Z\) is invertible.
Consequently
\[
  2^{j-1}(I+\alpha)A
  \subseteq (I+\alpha)(I+\alpha^2)A .
\]
The right hand side has exponent dividing \(2^\ell\),
so \(\alpha\equiv-I\bmod 2^{n-\ell-j+1}\).

For \(d=n-\ell-j+1\), this covers \(K_j\) by at most \(r\)
cosets of \(K_d\), one for each shift. We have \(d\ge j\)
and \(2d\ge n\). Thus \(K_d\) is abelian, and \(r!\)-th
powers in the preimage of \(K_j\) land in the metabelian
preimage of \(K_d\). Two iterates of \(Q\) complete the
descent. For \(n\) below the stated threshold, successive
commutator depths in \(K_j\) double from \(j\) until they
reach \(n\); this already gives a derived-length bound.

In particular, at precision \(j=2\) the second condition
holds for any shift satisfying \(s^2\equiv I\bmod4\),
even when \(s\not\equiv I\bmod2\). If its image is also
central in \(P/K_2\), and this holds for all shifts, the
quotient has exponent dividing four as before. In that case
one fourth power enters the preimage of \(K_2\) and gives
uniform descent on all of \(F\). In general, the lemma
reduces to the action modulo \(2^j\) whenever the conditions
hold. It leaves out persistent \(-1\) directions of the
squared action if their quartic norm is small.

Centrality alone of the shift images in \(P/K_j\) suffices for
a uniform power into \(K_j\). With these shift images denoted
by \(s_i\), every \(p\) in the quotient has
\(p^4\in\{s_i^{-4}:1\le i\le r\}\).
Applying the same observation to all powers of \(p\)
shows that the cyclic group generated by \(p^4\) has at most
\(r\) elements. Thus \(P/K_j\) has exponent dividing \(4r!\).
Under the norm conditions of the lemma, the power map and
the congruence-kernel descent therefore give a uniform
positive identity on \(F\).

### A squared action close to minus one gives a quadratic fibre

For \(j\ge2\) one can add a third allowed condition to the
congruence-kernel criterion:
\[
  s^2\equiv -I\pmod 4.
\]
The three conditions can be used on different shifts.
For each action \(k\in K_j\), choose a shift hitting at least
\(1/r\) of the inputs in the corresponding abelian coset.
Some one shift is chosen on at least \(1/r\) of \(K_j\).
At high enough \(n\), the nonzero-norm condition cannot
hold for that shift as before. If the bounded-inverse
condition holds, a single coset of \(K_d\) then has size
at least \(|K_j|/r\), which is all the earlier proof needs.

In the additional case let \(\alpha=ks\) for the chosen
actions \(k\). A passing point gives \(\alpha^4=I\).
Since \(\alpha^2\equiv -I\bmod 4\), the factor
\(I-\alpha^2\) is twice an invertible matrix. From
\((I-\alpha^2)(I+\alpha^2)=0\) it follows that
\(\alpha^2=-I\) modulo \(2^{n-1}\).
In the reduced action choose one such element \(a\).
Every other such element has the form \(ua\), where
\(u\) is in the image of \(K_j\), and satisfies
\((ua)^2=a^2\). Thus conjugation by \(a\) inverts each
of these \(u\). Uniform projection and translation
show that they account for at least \(1/r\) of the
reduced congruence kernel. This kernel is a 2-group,
so Bors gives a derived-length bound for it in terms of
\(r\). The lost congruence layer \(K_{n-1}\) and \(A\)
are abelian, adding at most two derived steps to the
descent on the preimage of \(K_j\). Small \(n\) can be
handled by the same commutator-depth bound as before.
[Bors, Theorem 1.1.3(1)](https://arxiv.org/abs/1601.04311)

This includes pure quarter-turn actions. The next case is
a shifted action for which the squared action has substantial
directions of both signs, with no invariant decomposition
suitable for the block argument.

### Centralizing the shift squares handles mixed signs without splitting the lattice

Let \(A\) be a normal homocyclic abelian 2-subgroup of exponent
\(2^n\) in \(F\), with faithful action of \(P=F/A\), and assume
a cover by \(r\) shifted quartics. Suppose the shift actions
\(s_i\) satisfy \(s_i^4=I\). Take a subgroup \(L\) of the
modulo-four congruence kernel of \(P\), normalized by the shifts
and centralizing their squares. The preimage of \(L\) in \(F\)
has derived length bounded solely by \(r\).

For every \(k\in L\), choose a shift hitting at least \(1/r\)
of the inputs in the abelian coset with action \(k\).
One shift \(s\) is chosen on at least \(1/r\) of \(L\).
For these \(k\), write \(\alpha=ks\), \(T=s^2\), and
\(\beta=\alpha^2 T\). We have \(T^2=I\), \(\alpha^4=I\),
and \(\alpha\) commutes with \(T\). Also
\(\beta\equiv I\bmod4\), so \(I+\beta=2U\) for an
invertible matrix \(U\).
Write \(N=I+\alpha+\alpha^2+\alpha^3\) for the quartic norm.
Its image has order at most \(r\) by the affine fibre bound.
Let \(\ell=\lfloor\log_2 r\rfloor\).

The two signs can be treated by \(I+T\) and \(I-T\) without
any integral eigenspace decomposition. On their images,
respectively, \(T\) acts as \(+I\) and \(-I\). Hence
\[
  N(I+T)=(I+\beta)(I+\alpha)(I+T)
        =2U(I+\alpha)(I+T).
\]
The norm image is killed by \(2^\ell\), so
\(2^{\ell+1}(\alpha^2-I)(I+T)=0\), after removing \(U\)
and multiplying by \(\alpha-I\). On the other image,
\((I-\alpha^2)(I-T)=(I+\beta)(I-T)\).
Since \(\alpha^4=I\), this gives
\(2(I+\alpha^2)(I-T)=0\), again using invertibility of \(U\).
Adding the two estimates yields
\[
  2^{\ell+2}(\alpha^2-T)=0.
\]
Thus all the chosen shifted elements have the same square
\(T\) modulo \(2^{n-\ell-2}\), even when \(T\) mixes signs.

If \(n\ge 2\ell+4\), the congruence kernel lost in that
reduction is abelian. Choose a passing element \(a\) from
the selected coset in the reduced action. The other selected
elements are \(ua\), with \(u\) in the image of \(L\), and
\((ua)^2=a^2\). They give an inversion fibre of density
at least \(1/r\), so Bors bounds the derived length of the
image of \(L\). The lost congruence layer and \(A\) cost
at most two derived steps. For smaller \(n\), the depth
doubling bound for \(L\) already suffices. Since the preimage
is invariant under the shifts, the uniform cover operator
\(Q\) gives the promised descent.
[Bors, Theorem 1.1.3(1)](https://arxiv.org/abs/1601.04311)

In particular this controls the whole modulo-four kernel
when it centralizes the marked squares. Unlike the
block-filtration approach, the calculation allows the
involution \(T\) to lack an integral direct-sum splitting.

### The mixed-sign argument can centralize squares only on the graded module

Under the preceding hypotheses on \(A,F,P\), suppose that a
\(P\)-invariant filtration of \(A\) has length \(h\) and free
layers over \(\mathbb Z/2^n\mathbb Z\). Let \(L\) be a subgroup
of the modulo-four kernel of \(P\), normalized by the shifts.
The mixed-sign argument still applies if the images of \(L\)
centralize the squares of the shifts on the direct sum of
the layers, and the shifts have order dividing four there.
There is no commutation or order requirement on their
off-diagonal entries.

Indeed, choose a shift hitting at least \(1/r\) of each
\(A\)-coset over \(L\), and select one used on at least
\(1/r\) of \(L\). The image of each layer's norm has
exponent dividing \(2^{\lfloor\log_2 r\rfloor}\), since
it is a subquotient of the norm image on \(A\). The calculation
with \(I+T\) and \(I-T\) therefore gives the same square
on all layers modulo \(2^{n-\lfloor\log_2r\rfloor-2}\).
The same passing elements simultaneously form the inversion
fibre in the image of \(L\) on the product of those reduced
layers. This image has uniformly bounded derived length by
Bors. For high \(n\), the congruence kernel on the full graded
module is abelian. The kernel of the full graded action
consists of unitriangular matrices and has derived length
at most \(\lceil\log_2 h\rceil\). Together with \(A\), these
give a bound solely in terms of \(r,h\) for the preimage
of \(L\), with the usual depth doubling argument for small \(n\).
[Bors, Theorem 1.1.3(1)](https://arxiv.org/abs/1601.04311)

One can weaken centralization on the full graded module
to bounded conjugacy orbits there. Let \(S\) be the group
generated by the shift actions, suppose \(S\) is finite of
bounded order, and suppose every shift square has at most
\(M\) conjugates under \(L\) on the graded module. Intersect
the centralizers in \(L\) of the \(S\)-conjugates of all
shift squares on that module. The intersection is normalized
by \(S\), and its index is at most \(M^{r|S|}\): normalizing
\(L\) by \(S\) gives the same orbit bound on every conjugate.
Apply the preceding case to the intersection. Before descent
apply a factorial power of the index bound, which enters the
intersection even without normality in \(L\), by the action
on its cosets. For fixed coefficients in a locally finite
group the bound on \(|S|\) is automatic.

The corresponding orbit bound on the full module cannot be
forced by a small cover. Write \(A=B\oplus C\) with \(B\) of
rank one and \(C\) of rank two. Let \(s\) act as \(-I\) on
\(B\) and a quarter turn on \(C\). Let \(K\) consist of
\(I+X\) for maps \(X:B\to C\) with entries divisible by
four, extended by zero on \(C\). This group is abelian
and is normalized by \(s\). In \(A\rtimes(K\rtimes\langle
s\rangle)\), every action \(\alpha=ks^i\) with \(i\) odd
has zero quartic norm: \(\alpha+I\) maps \(A\) into \(C\),
on which \(\alpha^2+I=0\). Such actions have fourth power
one as well, so \(1,s\) give a two-shift quartic cover.
Conjugating \(s^2\) by \(I+X\) changes it by \(2X\).
The \(K\)-orbit of \(s^2\) thus has size \(2^{2(n-3)}\)
for \(n\ge3\), although on the two-layer filtration all the
square orbits are singletons.

One can also make the square orbit large with no proper invariant
free filtration. In the last example put \(m=\lceil n/2\rceil\)
and use \(K=\{I+2^m X\}\), where now \(X\) ranges over
both off-diagonal directions \(B\to C\) and \(C\to B\).
Products of two perturbations vanish modulo \(2^n\), so
\(K\) is still abelian and is normalized by \(s\).
For \(i\) odd the quartic norm of \((I+2^m X)s^i\)
is the sum of the changes caused by the two individual
off-diagonal directions, since terms containing two
perturbations vanish. Each triangular action has zero norm:
in one direction \(I+\alpha\) maps into \(C\), on which
\(I+\alpha^2=0\), and in the other \(I+\alpha^2\) maps
into \(B\), on which \(I+\alpha=0\). Thus \(1,s\) still
give a two-shift cover.

Any \(K\)-invariant free direct summand gives a subspace
modulo two invariant under all \(X\), using
\(W\cap 2^m A=2^m W\) for a direct summand \(W\).
The off-diagonal maps in both directions have no common
proper nonzero invariant subspace. A vector with nonzero
\(B\)-component generates all of \(C\) under \(B\to C\);
a nonzero vector in \(C\) gives \(B\) under some \(C\to B\).
Thus the only admissible free filtration here has one layer.
On it the orbit of \(s^2\) under \(K\) has size
\(2^{4(n-m-1)}\) for \(n\ge4\), since the commutator with
\(s^2\) multiplies the four independent off-diagonal entries
by \(2^{m+1}\) up to sign. This shows that the filtration and
orbit hypothesis is genuinely conditional. In this example
the congruence kernel is itself abelian, suggesting that one
should control the group generated by the displacements,
beyond bounding their number.

### Reweighting the lattice permits shallow square displacements

The mixed-sign argument only needs the shift squares to
centralize the relevant congruence action at a fixed fraction
of the available precision. Moreover that precision can be
measured on a different lattice. Let \(A,F,P,L\) have the
same meaning as above, with \(A\) free over
\(\mathbb Z/2^n\mathbb Z\) and \(L\) in the modulo-four kernel.
In some basis choose weights \(0\le w_i\le t<n\) and put
\(D=\operatorname{diag}(2^{w_i})\). Suppose the matrices
for \(L\) and the shifts have integral conjugates \(DUD^{-1}\)
for 2-adic lifts \(U\) of those matrices. This gives a
homomorphism on the group they generate, modulo
\(2^{n-t}\): products of lifts agree with lifts of products
modulo \(2^n\), and conjugation by \(D\) loses at most \(t\)
bits. All integral conjugates are invertible, because
conjugation preserves the determinant.

Suppose that, modulo \(2^p\) for some \(2\le p\le n-t\),
the reweighted image of \(L\) is trivial modulo four and
centralizes the shift squares, and the shifts have order
dividing four. Assume \(p\ge\eta n\) for a fixed \(\eta>0\).
Then the preimage of \(L\) in \(F\) has derived length
bounded solely by \(r,\eta\).

For every original action \(k\in L\), take a shift hitting
at least \(1/r\) of its abelian coset. The same shift
is selected on at least \(1/r\) of \(L\). The corresponding
original quartic norm matrices have entries divisible by
\(2^{n-\ell}\), where \(\ell=\lfloor\log_2r\rfloor\), because
their image has exponent dividing \(2^\ell\). Reweighting
preserves the divisibility \(2^{n-t-\ell}\), so all these
actions satisfy the same norm exponent bound modulo
\(2^p\). Apply the mixed-sign calculation there. For
\(d=p-\ell-2>0\) the selected shifted actions have the
same square modulo \(2^d\), giving the dense inversion
fibre in the reweighted image of \(L\). Bors bounds its
derived length. That image is a 2-group because \(L\) is.
[Bors, Theorem 1.1.3(1)](https://arxiv.org/abs/1601.04311)

For the kernel in \(L\), take 2-adic matrix lifts integral
in both lattices. Their differences from the identity
have depth at least \(d\) in the reweighted lattice.
Commutator depths add there, so the \(b\)-th derived term
has depth at least \(2^b d\). Returning to the original
lattice costs at most \(t\) bits. Thus this derived term
is trivial on \(A\) as soon as \(2^b d\ge n+t\).
For \(p\ge 2(\ell+2)\), this bounds \(b\) solely by \(\eta\).
If \(p<2(\ell+2)\), the bound \(p\ge\eta n\) instead
bounds \(n\), and the original modulo-four kernel has
bounded derived length by depth doubling. Adding the
abelian normal subgroup \(A\) completes the claim.
No reweighting is necessary when the shift-square
displacements are already deep in the original lattice.

For example, in the two-way perturbation construction take
depth two for \(B\to C\) and depth \(n-2\) for \(C\to B\).
Products of two perturbations still vanish and the same
two quartic shifts still cover. The subgroup has no
nontrivial invariant free filtration for the same
modulo-two reason, now testing the two directions with
their respective depths. Its shift-square displacements
can have depth three even for arbitrarily large \(n\).
Weight \(C\) by \(t=\lfloor n/2\rfloor-2\) and \(B\) by
zero, with \(n\ge4\). Then the two perturbation depths
become \(\lfloor n/2\rfloor\) and \(\lceil n/2\rceil\).
The squares centralize that reweighted action modulo
\(2^{\lfloor n/2\rfloor}\), and the criterion applies.

For a fixed basis and generating set, the weight conditions
can be expressed as difference inequalities. For every
nonzero entry at row \(u\), column \(v\), with valuation
\(a\), a desired reweighted depth \(b\) gives
\(w_v-w_u\le a-b\). Use \(b=0\) on the shift matrices,
\(b=2\) on the differences from identity of the generators
of \(L\), and \(b=p\) on the matrices \(s_i^4-I\) and the
differences \(ks_i^2-s_i^2k\) for the generators \(k\)
of \(L\). The latter conditions imply centralization for
all of \(L\), because the reweighted matrices are invertible.
Valuations can be truncated at \(n\), since a zero entry
modulo \(2^n\) remains zero modulo \(2^p\) when the weight
spread is at most \(n-p\). Bounds on this spread are
additional difference inequalities obtained by adjoining a
reference weight zero.

Thus the weights at precision \(p\) exist exactly when
the associated directed inequality graph has no negative
cycle. Summing constraints proves necessity. For
sufficiency, shortest path distances from an auxiliary
vertex give integer weights, since each distance satisfies
the inequality for every outgoing edge. In particular,
cycles of displacement entries enforce a lower bound on
their average valuation. The open question for this
approach is whether one can choose a basis or a subgroup
of bounded index in which the cover rules out the
obstructing cycles.

### A basis-independent obstruction to forcing deep centralization

The reweighting condition is not forced by a bounded shifted
quartic cover, even after restricting the congruence kernel to
bounded index. Put \(R=\mathbb Z/2^n\mathbb Z\) and take \(A=R^8\)
as four rank-two blocks. Let \(K\) act diagonally, with matrix
\(\operatorname{diag}(u_j,u_j^{-1})\) on block \(j\), where
the \(u_j\in 1+4R\) are independent. Let \(a\) act by the
quarter turn on every block, and let \(c\) cyclically permute
the four blocks. These are commuting actions of order four
normalizing \(K\), and \(\langle a,c\rangle\) intersects \(K\)
trivially. Set
\[
  P=K\rtimes\langle a,c\rangle,\qquad F=A\rtimes P.
\]
Here \(K\) is the modulo-four kernel of the action of \(P\).
Every element over the \(a\)-coset of \(F\) modulo
\(A\rtimes K\) has fourth power one. On each block its action
is \(\operatorname{diag}(u,u^{-1})J\), where \(J\) is the
quarter turn, and the square of this block matrix is \(-I\).
Its quartic norm is zero. The sixteen shifts \(h^{-1}a\)
for \(h\in\langle a,c\rangle\) therefore cover \(F\).

Consider any cover of \(F\) using at most \(r\) shifts,
with \(r<2^n\). At least one shift must have odd \(c\)-component
in the quotient by \(A\rtimes K\). Otherwise consider the
input coset \(Ac\). Its image under each shift has an odd
\(c\)-component, so its action permutes all four blocks
in a cycle. On that image coset, one output block of the
quartic norm is surjective, since the four summands use
different input blocks with invertible coefficients. The
passing fraction of the test is at most \(2^{-n}\)
(and is zero if there is no passing element). The \(r\) tests
cannot cover \(Ac\).

Let \(s\) be such a shift. On \(K\), conjugation by \(s^2\)
exchanges blocks zero and two. The even \(a\)-component
acts trivially on \(K\), as does any \(K\)-component.
Let \(L\le K\) have index at most \(B\). The element \(k\)
acting by \(\operatorname{diag}(u,u^{-1})\) on block zero
and trivially on the other blocks lies in \(L\) if
\(u=5^{B!}\) modulo \(2^n\): it is the \(B!\)-th power of
the corresponding element with \(u=5\). The commutator
of \(k\) with \(s^2\) is diagonal and has \(u\) or \(u^{-1}\)
as an eigenvalue. The 2-adic valuation of \(u-1\) is
\[
  2+v_2(B!).
\]
To see this, each squaring of a number congruent to one
modulo four raises the valuation of its difference from
one by exactly one, while an odd power preserves that
valuation.

Use this diagonal matrix as a 2-adic lift of the commutator.
In any basis, on any reweighted lattice where the action
is defined modulo \(2^p\) with the required precision loss
accounted for, the commutator cannot be trivial modulo
\(2^p\) for \(p>2+v_2(B!)\) and \(n>2+v_2(B!)\).
If it were, the difference between the lifted commutator
and \(I\), divided by \(2^p\), would be integral on that
lattice. Its eigenvalue \((u-1)/2^p\) would then satisfy a
monic polynomial with integral coefficients, contrary to its
negative valuation. Changing the lift cannot affect the
matrix modulo \(2^p\) after the stipulated loss of precision.

Thus no choice of a bounded-size cover, bounded-index
restriction of \(K\), basis, or reweighting can give the
proportional centralization condition for these groups.
The groups themselves have derived length at most three,
because \(K\), \(P/K\) and \(A\) are abelian. The obstruction
shows that bounded derived length of the displacement
subgroup can be strictly more useful than depth or size
bounds on the individual displacements.

### Abelian square displacements suffice without a depth bound

Let \(A\) be a normal homocyclic abelian 2-subgroup of exponent
\(2^n\) in \(F\), with faithful action of \(P=F/A\), and assume
a cover by \(r\) shifted quartics. Let \(L\) be a subgroup
of the modulo-four kernel of \(P\), normalized by the shifts.
Suppose \(D\le L\) is abelian, normal in the group generated
by \(L\) and the shift actions, and contains
\[
  [L,s_i^2]\quad\text{and}\quad s_i^4
\]
for every shift action \(s_i\). Then the preimage of \(L\)
in \(F\) has derived length bounded solely by \(r\).
There is no depth or orbit bound on the elements of \(D\).

Set \(E=\langle x\in L:x^2\in D\rangle\); this contains \(D\)
and is invariant under \(L\) and the shifts. For matrices
\(X,Y\equiv I\bmod4\), write \(Z=XY-YX\) and let \(T_X,T_Y\)
be the linear maps on the matrix module given by
\[
 T_X(W)=W+\tfrac12\big((X-I)W+W(X-I)\big),
 \qquad
 T_Y(W)=W+\tfrac12\big((Y-I)W+W(Y-I)\big).
\]
Choose integral representatives to form the halves. Both
maps are invertible modulo \(2^n\) because each is the
identity modulo two. The identities
\[
 X^2Y-YX^2=2T_X(Z),\qquad
 X^2Y^2-Y^2X^2=4T_YT_X(Z)
\]
follow by expanding the additive commutators.
If \(X^2,Y^2\) commute, applying the two inverse maps
gives \(4Z=0\). Thus every pair of generators of \(E\)
commutes modulo \(2^{n-2}\), since their squares belong
to the abelian group \(D\). The image of \(E\) modulo
\(2^{n-2}\) is abelian. For \(n\ge4\) the last two
congruence layers also form an abelian kernel.
For \(n<4\) the whole modulo-four kernel is already
abelian. Hence \(E\) has derived length at most two.

For each \(k\in L\), some shift \(s\) gives \((ks)^4=1\)
in \(P\), by lifting \(k\) to \(F\) and using the cover.
Choose one shift that succeeds on at least \(1/r\) of
\(L\). Modulo \(D\), conjugation by \(s\) is involutory
on \(L/D\) and \(s^4=1\). Writing \(\alpha\) for the
conjugation action, the quartic equation becomes
\((k\alpha(k))^2=1\) modulo \(D\).
Thus \(k\alpha(k)\in E\) for those \(k\). The induced
action on \(L/E\) inverts at least \(1/r\) of its elements,
since quotient fibres have equal sizes. Bors bounds
the derived length of the 2-group \(L/E\).
The bound for \(E\) and the abelian subgroup \(A\) then
give the result. The preimage is invariant under the
coefficients, so the cover operator gives uniform
positive descent there.
[Bors, Theorem 1.1.3(1)](https://arxiv.org/abs/1601.04311)

In the diagonal four-block example, take \(L=D=K\).
The square displacements are shallow and have large
orbits, but lie in the abelian diagonal group. This
criterion controls them using their subgroup structure.

### Taking bounded power roots costs only bounded derived depth

The abelian condition on \(D\) in the preceding criterion can be
replaced by bounded derived length. The following interpolation
argument works uniformly in the matrix rank.

Let \(G\le I+4M_l(\mathbb Z/2^n\mathbb Z)\), let \(D\lhd G\)
have derived length at most \(d\), and fix \(b\ge1\). Put
\(E=\langle x\in G:x^{2^b}\in D\rangle\). Then
\[
  \operatorname{dl}(E)\ \le\ d+\lceil\log_2(b+2)\rceil .
\]
In fact, for any group word \(w\) that is a law on \(D\),
and any tuple of these roots \(X_1,\ldots,X_s\), one has
\(w(X_1,\ldots,X_s)=I\bmod 2^{\lceil n/(b+2)\rceil}\).

To prove the word estimate, lift the \(X_i\) to invertible
2-adic matrices congruent to \(I\) modulo four. For each
variable let \(M_i\) be the tensor product of its copies
\(X_i\) and \(X_i^{-1}\), one factor per occurrence in
\(w\) with the appropriate sign. Multiplying the matrix
factors in word order is an integral linear map \(\lambda\)
on the tensor of their endomorphism spaces. Regrouping
the factors by variable gives
\[
 w(X_1^{t_1},\ldots,X_s^{t_s})
   =\lambda\bigl(M_1^{t_1}\otimes\cdots\otimes M_s^{t_s}\bigr).
\]
Each \(M_i\equiv I\bmod4\). Set \(Z_i=M_i^{2^b}-I\);
successive squaring gives \(Z_i\equiv0\bmod 2^{b+2}\).
For nonnegative integers \(m_i\), the word evaluated at
\(t_i=2^b m_i\) is \(I\) modulo \(2^n\), since all inputs
belong to \(D\). Applying finite differences in the \(m_i\)
shows that
\(\lambda(Z_1^{k_1}\otimes\cdots\otimes Z_s^{k_s})\)
is divisible by \(2^n\) for each nonzero multi-index
\((k_1,\ldots,k_s)\). It is also divisible by
\(2^{(b+2)\sum_i k_i}\).

Now substitute the binomial series
\[
 M_i=\sum_{k\ge0}\binom{1/2^b}{k}Z_i^k.
\]
It converges: for \(k\ge1\) the coefficient valuation
is \(-bk-v_2(k!)\ge-(b+1)k+1\), while \(Z_i\) has depth
at least \(b+2\). The series is the indicated root because
it commutes with \(M_i\), is \(I\bmod4\), and has \(2^b\)-th
power \(M_i^{2^b}\). A matrix congruent to \(I\bmod4\)
has no nontrivial finite 2-power order over \(\mathbb Z_2\):
each squaring increases the finite valuation of its
difference from identity by exactly one.
If \(q=\sum_i k_i>0\), the corresponding tensor term
after applying \(\lambda\) has valuation at least
\[
 \max(n,(b+2)q)-(b+1)q\ \ge\ n/(b+2).
\]
The term with \(q=0\) is \(I\), proving the estimate.
Using mixed differences before interpolation avoids any
loss depending on the number of variables.

Apply this to the derived word \(\delta_d\). The root
set is conjugation invariant in \(E\). The commutator
identities for products show inductively that all
\(\delta_d\)-values on this set generate \(E^{(d)}\):
at each step the previous set of values is again
conjugation invariant. Hence \(E^{(d)}\) lies in the
congruence subgroup of depth \(\lceil n/(b+2)\rceil\).
Doubling commutator depth proves the derived-length
bound.

In the shifted-quartic criterion use \(b=1\): the subgroup
generated by square roots of \(D\) has derived length
at most \(d+2\). If the marked square displacements
and fourth powers lie in a bounded-derived-length
normal subgroup \(D\), the rest of the inversion argument
is unchanged. Thus the loss of derived depth is uniform
without any congruence-depth or conjugacy-class bound on
the displacements.

Only the displacements of the shift selected by the density
argument are needed. For a shift \(s\) normalizing \(L\),
the subgroup \(D=\langle k^{-1}s^2ks^{-2}:k\in L\rangle\)
is normal in \(L\) and invariant under \(s\). Normality
follows by expanding the displacement of \(xy\) as the
conjugate by \(y\) of the displacement of \(x\), multiplied
by the displacement of \(y\).

If \(s\) succeeds for any \(k\in L\), then \(s^4\in L\):
the image of \(ks\) in \(\langle L,s\rangle/L\) has fourth
power one. Modulo \(D\), the element \(s^4\) centralizes
\(L/D\). Thus adjoining \(s^4\) to \(D\) gives a normal,
\(s\)-invariant subgroup of \(L\) of derived length at most
one more than that of \(D\). Applying the root lemma to this
enlarged subgroup removes the assumption that \(s^4\)
was in \(D\) initially. In particular it suffices to bound,
for each shift separately, the derived length of the
subgroup generated by its square displacements.

### A dense matrix fibre on powers extends to all powers at proportional precision

Let \(M\equiv I\bmod4\) be an invertible 2-adic matrix and
let \(f(t)=\lambda(M^t)-C_0\) for an integral linear map
\(\lambda\) and a fixed integral matrix \(C_0\). Suppose
\(f(t)=0\bmod2^n\) on at least \(1/r\) of the integers
\(0\le t<2^n\). Then for all integers \(t\),
\(f(t)=0\bmod2^{p}\), where \(p\ge c(r)n\) for a positive
constant \(c(r)\), provided \(n\) exceeds a bound in terms
of \(r\). Neither bound depends on the dimensions involved.

Put \(\ell=\lceil\log_2(2r)\rceil\), \(C=6(\ell+1)\), and
\(a=2C\). Choose a residue class \(t_0\bmod 2^a\) whose
relative density of passing integers is at least \(1/r\).
Its passing parameters \(u=(t-t_0)/2^a\) form a set \(S\)
of density at least \(1/r\) in \(0\le u<2^{n-a}\).
For distinct uniformly chosen \(u,v\) from \(S\), conditional
on \(u\) the chance that \(v_2(u-v)\ge j\) is at most
\(\min(1,2r\,2^{-j})\). Thus the expected valuation is at
most \(\ell+1\).

Write \(D=\lfloor n/(a+2)\rfloor\). For sufficiently large
\(n\), choose \(2D+2\) distinct elements of \(S\). There is
a choice with the sum of all incident pair valuations
at most \((2D+2)(2D+1)(\ell+1)\), by the expectation
bound. Discard the \(D+1\) nodes with largest incident sums.
For each remaining node the sum of valuations against
the other remaining nodes is at most
\(2(2D+1)(\ell+1)\le CD\). This is the valuation
of its Lagrange denominator.

Write \(Z=M^{2^a}-I\), of depth at least \(a+2\).
On \(t=t_0+2^a u\), use the polynomial
\[
 P(u)=\lambda\!\left(M^{t_0}\sum_{k=0}^D \binom{u}{k} Z^k\right)-C_0.
\]
At every nonnegative integer \(u\) it agrees with \(f(t)\)
modulo \(2^n\), because the omitted terms have depth
at least \((D+1)(a+2)\). The chosen node values of \(P\)
vanish modulo \(2^n\). Lagrange interpolation gives
\(P(u)=0\bmod2^{n-CD}\) for all integers \(u\), since the
numerators of the Lagrange factors are integral there.
In particular \(f(t_0+2^a u)\) has that divisibility for
all nonnegative integers \(u\).

The power-root interpolation argument applied to
\(\lambda'(Y)=\lambda(M^{t_0}Y)\) now gives
\(f(t_0+t)=0\bmod2^p\) for all nonnegative \(t\), with
\(p=\lceil (n-CD)/(a+2)\rceil\). Namely the powers
\((M^t)^{2^a u}\) are among the already controlled
arguments, so finite differences and the \(2^a\)-th root
series recover \(M^t\). Periodicity modulo \(2^n\) gives
the conclusion for every integer \(t\). With the
chosen constants \(n-CD\ge n/2\), so
\(c(r)=1/(2(a+2))\) suffices.

### Shifted quartic covers give a small linear norm on the congruence log span

Let \(P\) be a subgroup of invertible matrices modulo \(2^n\)
covered by \(r\) shifted quartics, and let \(L\) be a subgroup
of its modulo-four kernel normalized by the shifts. For
each \(X\in L\), one shift \(s\) satisfies \((X^t s)^4=I\)
for at least \(1/r\) of the exponents in \(0\le t<2^n\).
The matrix entry functions of the fourth power are integral
linear maps on the fourth tensor power of \(X^t\), by the
word linearization above. The density interpolation
therefore gives \((X^t s)^4=I\bmod2^p\) for all integers \(t\),
where \(p\ge c(r)n\), uniformly in \(X\). In particular
\(s^4=I\bmod2^p\) for any selected shift.

Let \(H=\log X\), which is defined modulo \(2^n\)
on this congruence subgroup using an integral 2-adic lift.
Changing the lift does not change \(H\) modulo \(2^n\):
the difference of the \(k\)-th powers in the log series
has depth at least \(n+2(k-1)\) before dividing by \(k\).
For \(j=\lfloor p/2\rfloor\), substitute \(t=2^j\).
The four conjugate factors in \((X^t s)^4s^{-4}\)
have product
\[
 I+2^j\sum_{i=0}^3 s^i Hs^{-i}\pmod{2^{2j+3}},
\]
by expanding the exponentials to first order. This implies
that the selected norm \(N_s(H)=\sum_{i=0}^3s^i Hs^{-i}\)
vanishes modulo \(2^{q}\) with \(q=p-j\).

Let \(V\) be the additive span of the logarithms of \(L\).
For \(H=\sum_i z_i\log X_i\in V\) with integral \(z_i\),
put \(j'=\lfloor q/2\rfloor\) and form
\(Y=\prod_i X_i^{2^{j'}z_i}\in L\).
The same first-order expansion gives
\(\log Y=2^{j'}H\bmod 2^{2j'+3}\), independent of
the number of summands. Since \(\log Y\) passes some selected
norm modulo \(2^q\), the same norm of \(H\) vanishes
modulo \(2^{q-j'}\). Thus the reduced additive span is
covered by at most \(r\) kernels of linear norms. One fixed
selected shift has kernel of index at most \(r\) in this
span. Since its norm image is a finite 2-group, its norm
annihilates the entire span after a further loss of at
most \(\lfloor\log_2 r\rfloor\) bits.

This gives a single small norm on the log span at precision
proportional to \(n\), without a bound on shift-square
displacements. A remaining step is to extend that
bound to the Lie algebra generated by the span and then
transfer the depth-three Lie calculation to the group.

### Uniform derived length of the modulo-four kernel

The log-span argument extends to the Lie algebra and gives
a derived-length bound for \(L\) solely in terms of \(r\).
Here no condition on the square displacements is required.

Choose the shift \(s\) found above and let \(N\) be a
precision proportional to \(n\) at which its linear norm
annihilates the log span. Choose log lifts \(H_X=\log X\)
and let \(\mathfrak l\) be the integral 2-adic Lie algebra
generated by them. We first show that the same norm
annihilates \(\mathfrak l\) modulo \(2^R\) for
\(R=\lfloor 2N/9\rfloor\).

For a bracket monomial \(Y\) of weight \(m\) in the \(H_X\),
replace each logarithm by the curve \(X^t\) and each
bracket by the group commutator. The resulting curve
\(W(t)\) lies in \(L\) for integer \(t\), and the coefficient
of \(t^m\) in \(\log W(t)\) is \(Y\), by the leading
term of a commutator. Each positive-degree \(k\)
coefficient of \(X^{\pm t}=\exp(\pm tH_X)\) has
depth at least \(k+1\), since \(H_X\) has depth two
and \(v_2(k!)\le k-1\). This estimate persists for
the coefficients of \(W(t)-I\) under multiplication.
In the logarithm series the terms with \(j\) factors
at degree \(k\) have depth at least \(k+j-v_2(j)\ge k+1\).
Thus the same estimate holds for \(\log W(t)\).

Apply the norm to this log curve, substitute \(t=4u\),
and truncate at degree \(D=\lfloor N/3\rfloor\).
The tail has depth at least \(N\). At the consecutive
nodes \(u=0,\ldots,D\) the polynomial is zero modulo
\(2^N\), by the bound on the log span. The Lagrange
denominators are \(j!(D-j)!\) up to sign, of depth
at most \(D\). The coefficients are therefore all
divisible by \(2^{N-D}\). For \(m\le D\) this gives
depth at least \(N-D-2m\) for the norm of \(Y\), and
its natural depth is at least \(m+1\). The maximum
of these bounds is at least \(2N/9\).
If \(m>D\) the natural depth alone suffices.
This proves the claim on \(\mathfrak l\).

Work modulo \(2^R\) and extend scalars by \(i\) with
\(i^2=-1\). The automorphism \(T=\operatorname{Ad}(s)\)
preserves the reduced Lie algebra, since \(s\) normalizes
\(L\), and \(T^4=I\) at this precision.
For \(H\) in this Lie algebra put
\(H_a=\sum_{j=0}^3i^{-aj}T^j H\) for \(0\le a\le3\).
Then \(TH_a=i^a H_a\) and \(\sum_a H_a=4H\).
In the formal free Lie ring on such homogeneous letters,
graded by \(a\bmod4\), quotient by the ideal generated
by all degree-zero monomials. The direct depth-three
calculation above makes the third derived word zero
in this quotient. Every degree-zero monomial evaluates
to a \(T\)-fixed vector in our matrix Lie algebra, and
its norm is four times itself, hence zero. Therefore
four times the evaluation of the whole ideal is zero.
By multilinearity on eight inputs, \(4^9\) times each
third derived Lie word on the original inputs is zero
modulo \(2^R\). It follows that
\(\mathfrak l^{(3)}\subseteq 2^{R-18}M_l(\mathbb Z_2)\)
when \(R\ge18\). Extending scalars loses no divisibility
on the original matrices, because \(\mathbb Z_2[i]\)
is free over \(\mathbb Z_2\) with basis \(1,i\).

Finally consider the log of a third derived group word
on eight elements \(X_i\), with each \(X_i\) replaced
by \(X_i^t\). Its coefficients of degree \(m\) have
natural depth at least \(m+1\) as above. They are also
rational sums of Lie bracket monomials in
\(\mathfrak l^{(3)}\), with denominators of valuation
at most \(2(m-1)\). Here is a bound for those denominators.
For a single formal log commutator in two letters,
the degree-\(m\) associative coefficients have
denominators of valuation at most \(m-1\), by expanding
the exponentials and then the logarithm. More
explicitly, a term with \(j\) positive-degree factors
in the logarithm loses at most \(m-j+v_2(j)\le m-1\).
The homogeneous log commutator is a Lie polynomial
by the Baker–Campbell–Hausdorff formula. Applying the
Dynkin–Specht–Wever bracketing map and dividing by \(m\)
expresses it as a sum of bracket monomials with
denominator valuation at most \(m-1+v_2(m)\le2(m-1)\).
Every nonzero term uses both letters.
[Reutenauer, Dynkin–Specht–Wever formula](https://reutenauer.math.uqam.ca/wp-content/uploads/2024/04/Reutenauer1986_Chapter_TheoremOfPoincare-Birkhoff-Wit.pdf#page=17)

Substitute the two lower derived log commutators and
repeat, using their homogeneous terms. The valuation
costs add along the substitution tree. The sum of
the local arities minus one equals the number of
leaves minus one, namely \(m-1\). For each derived
step the terms use both inputs from the preceding
derived Lie algebra, so their brackets belong to
its derived algebra. This gives the asserted bound
and membership of the numerators in \(\mathfrak l^{(3)}\).

Writing \(R'=R-18\), the actual coefficients of the
log group word therefore have depth at least
\(\max(m+1,R'-2(m-1))\ge R'/3\). Summing at \(t=1\)
gives the same depth bound on the log, and exponentiating
gives it on the group displacement. All third derived
word values on \(L\) consequently lie in the
congruence subgroup of depth \(\lceil R'/3\rceil\).
They generate \(L^{(3)}\), so doubling commutator depth
bounds the remaining derived steps by a constant in
terms of \(r\), since \(R'\) is proportional to \(n\)
for sufficiently large \(n\). For the bounded range
of smaller \(n\), depth doubling from two suffices
without the argument.

The kernel from the action modulo four to the action
modulo two is abelian, as multiplication of \(I+2X\)
matrices modulo four adds their displacements. Thus the
full kernel of reduction modulo two has uniformly bounded
derived length. For these matrix groups it remains to
control the characteristic-two image when the dimension
is unbounded.

### The characteristic-two image is covered by cubic displacements

Let \(A\) be a normal homocyclic abelian 2-subgroup of exponent
\(2^n\) in \(F\), and suppose \(F\) has a shifted-quartic
cover with \(r<2^n\) shifts. Write \(H\) for the action
image on \(A/2A\). For any coset \(Ag\), some shift hits
at least \(1/r\) of its elements. The quartic norm on
the target coset is affine, so its linear part has image
of order at most \(r\). If its reduction modulo two
were nonzero, a unit entry would give at least \(2^n\)
values in one output coordinate. Thus the chosen
shifted action \(h\) modulo two satisfies
\[
  I+h+h^2+h^3=(h-I)^3=0.
\]
In particular the same \(r\) shifts give a cover of \(H\)
by this cubic displacement condition, which is stronger
than just fourth power one. The congruence-kernel theorem
bounds the derived length of the kernel of reduction
for the action modulo \(2^n\).

The cubic condition is distinct from an involution fibre.
For instance the rank-three augmentation module above
has cubic displacement and exact order four. Grishkov,
Oliveira and Sidki study groups satisfying the
unshifted cubic condition everywhere in ring
representations. Their ring-theoretic finite-rank
results are for a fixed number of generators and do not
directly give a bound for these covers in unbounded rank.
[On groups with cubic polynomial conditions](https://arxiv.org/abs/1401.5114)

### Tensor sections can turn cubic displacement into inversion

Suppose \(H\) has a faithful characteristic-two module \(V\)
and the tensor square \(V\otimes V\) occurs as a subquotient
of \(A/2A\). Then every shifted element selected above is
an involution or one in \(H\). To see this, such an
element acts on \(V\) by an operator \(U\) with \(U^4=I\).
If \(D=U-I\) has \(D^3\ne0\), use a fixed vector in
one tensor factor and a vector with \(D^3v\ne0\) in
the other. The quartic norm of \(U\otimes U\) on their
tensor is nonzero. If \(D^3=0\) but \(D^2\ne0\), expand
the four powers to get
\[
  I+U\otimes U+U^2\otimes U^2+U^3\otimes U^3
  =D\otimes D^2+D^2\otimes D.
\]
On \(v\otimes v\) with \(D^2v\ne0\), the two terms
are linearly independent simple tensors, so again the
norm is nonzero. Both cases contradict cubic displacement
on the tensor subquotient. Hence \(U^2=I\) and faithfulness
gives \(h^2=1\). The same proof works with \(V\otimes V^*\):
an order-four operator and its dual have the same Jordan
block sizes, so the two factors supply the required vectors
even when they are different modules.

If the original action of \(F/A\) on \(A\) is faithful,
the tensor hypothesis gives uniform positive descent.
The \(r\) shifts cover \(H\) by shifted squares, so
Bors bounds the index and derived length of the radical
of \(H\). The kernel of reduction modulo two in the
action of \(F/A\) has uniformly bounded derived length
by the congruence-kernel theorem. The preimage of the
radical in \(F\) has bounded index and bounded derived
length, including the abelian layer \(A\). A factorial
power and the required number of iterates of the cover
operator \(Q\) give the identity.
[Bors, Theorem 1.1.3(1)](https://arxiv.org/abs/1601.04311)

If both \(V\) and its exterior square occur as subquotients
instead, an order-four selected element can have only one
size-three block and all remaining blocks of size one.
Indeed a size-three block and any other nontrivial block
contribute their tensor product as a summand of the
exterior square. In the displayed tensor norm, use a
vector of length three in the first block and a vector
of length exactly two in the second. The term
\(D^2v\otimes Dw\) survives while the other term vanishes.
Thus selected squares act by rank at most one away
from the identity on \(V\). Controlling a cover with
these transvection squares is a weaker remaining case
than the general cubic displacement problem.

### The exterior-square case also gives uniform descent

Under the exterior-square hypotheses, every matrix in the
cubic fibre is either an involution (including the identity)
or has rank at most two away from the identity. Indeed,
in the order-four case the only nontrivial Jordan block
is the single block of size three. The cubic fibre has
density at least \(1/r\), because \(r\) of its translates
cover \(H\).

If involutions have density at least \(1/(2r)\), Bors's
theorem applies as in the tensor-square case. Otherwise
the set
\(S=\{h\in H:\operatorname{rank}(h-I)\le2\}\)
has density at least \(1/(2r)\). It is symmetric and
contains the identity. Let \(G=\langle S\rangle\), of
index at most \(2r\) in \(H\). Along a geodesic in the
Cayley graph of \(G\) with generators \(S\), the translates
of \(S\) based at every third vertex are disjoint:
an intersection would give distance at most two.
Thus each element of \(G\) is a product of at most
\(6r\) members of \(S\), since \(|G|/|S|\le2r\).
The inequality
\[
  \operatorname{rank}(xy-I)
  \le \operatorname{rank}(x-I)+\operatorname{rank}(y-I)
\]
bounds the rank displacement of every \(g\in G\) by \(12r\).

For each such \(g\), let \(W=(g-I)V\), an invariant subspace
of dimension at most \(12r\). Set \(m=|\mathrm{GL}_{12r}(\mathbb F_2)|\).
The order of \(g|_W\) divides \(m\), since a matrix on \(W\)
embeds in this general linear group by adding identity
coordinates. Hence \(g^m-I\) maps into \(W\) and vanishes
on \(W\), so its square is zero. In characteristic two
this gives \(g^{2m}=I\). Finally a \((2r)!\)-th power in
\(H\) lands in \(G\) by the coset action, so \(H\) has
exponent dividing \(2m(2r)!\).

In either case there is a uniform positive descent in \(F\)
under the same faithfulness assumption as for the tensor
square. In the exponent case the bounded power enters the
congruence kernel's preimage, and a bounded iterate of \(Q\)
kills it. In the involution case a factorial power enters
the preimage of the bounded-derived-length radical. One
can take a common multiple of the two proposed powers and
the larger number of iterates, uniformly over the finite
groups in question.
[Bors, Theorem 1.1.3(1)](https://arxiv.org/abs/1601.04311)

### A bounded defect in the exterior-square section still suffices

Let \(V\) and a quotient of \(\Lambda^2V\) with kernel
dimension at most \(b\) occur as characteristic-two
subquotients of the large abelian section. Assume \(V\)
is faithful for the characteristic-two action being tested.
For an element in the common cubic fibre on the two
subquotients, let \(j_3,j_2\) be the numbers of size-three
and size-two Jordan blocks on \(V\). On the full
\(\Lambda^2V\) the quartic norm has rank
\[
  2\binom{j_3}{2}+j_3j_2=j_3(j_3-1+j_2).
\]
To see this, decompose the exterior square of the direct
sum of Jordan blocks into the individual exterior squares
and the tensor products of distinct blocks. The norm on
a pair of size-three blocks is
\(D\otimes D^2+D^2\otimes D\) and has image of dimension
two. On a size-three and a size-two block it has rank one.
All other terms have zero norm, including the exterior
square of a single size-three block, which is its dual
since its determinant is one.

Since the norm vanishes on the quotient of
\(\Lambda^2V\), its rank in the full exterior square
is at most \(b\). For \(j_3\ge1\) this gives
\[
  \operatorname{rank}(h-I)|_V=2j_3+j_2\le b+2,
\]
because \(j_3(j_3-1+j_2)-(2j_3+j_2-2)
=(j_3-1)(j_3-2+j_2)\ge0\). Thus the earlier
density dichotomy applies with rank threshold \(b+2\):
either involutions have density at least \(1/(2r)\),
or the rank ball of radius \(b+2\) does. In the latter
case the same geodesic argument gives a uniform exponent.
The exterior-square descent is therefore stable under a
bounded-dimensional kernel in that section.

### Simultaneous affine fibres on class-two normal sections

The same shift can be selected on several large abelian
sections, even when they are not subquotients of a single
abelian normal subgroup. Let \(B\lhd F\) act trivially on
each abelian normal section \(A_i=N_i/M_i\) with
\(M_i\le N_i\le B\). For a fixed coset \(Bg\), some
one shift passes on at least \(1/r\) of its elements.
For every \(i\), that test has at least this density on
one coset of \(N_i\) inside \(Bg\), by averaging.
Since \(B\) acts trivially on \(A_i\), the action of
the shifted coset on all the \(A_i\) is the action of
the same shifted element of \(F/B\). After projecting
the chosen \(N_i\)-coset to \(F/M_i\), its passing
fraction cannot decrease, by equal quotient fibres.
A passing representative shows that the quartic norm
on \(A_i\) is the affine linear part of this test.
Consequently each norm image has order at most \(r\).

Now take \(B\) nilpotent of class two, with
\(A_1=B/Z(B)\) and \(A_2=Z(B)\) both homocyclic
abelian 2-groups of exponents \(2^{n_1},2^{n_2}\).
Set \(n=\min(n_1,n_2)\) and assume \(2^{n-4}>r\).
There is an equivariant alternating commutator map
\[
  \beta:\Lambda^2(A_1/2A_1)\longrightarrow A_2/2A_2,
\]
induced by the commutator pairing. Apply simultaneous
selection to these two sections. For the selected
shifted action, its two matrices on \(A_i/2^n A_i\)
have order dividing four and norm image of order
at most \(r\). The cyclic lifts \(U_1,U_2\) therefore
have no fixed vectors over \(\mathbb Q_2\): a fixed
vector on either section would give at least \(2^{n-4}\)
norm values. The lifts agree with the original actions
modulo \(2^{n-2}\).

Lift the matrix of the commutator map on the reduced
sections to an integral matrix \(C\). Equivariance
gives \(U_2C=C\Lambda^2 U_1\bmod2^{n-2}\).
Averaging gives an exact intertwiner
\[
   \widetilde C=\tfrac14\sum_{t=0}^{3}
   U_2^{-t} C(\Lambda^2 U_1)^t.
\]
It is integral and agrees with \(C\) modulo \(2^{n-4}\),
since every summand agrees with \(C\) modulo \(2^{n-2}\).
The map \(\widetilde C\) annihilates the fixed space of
\(\Lambda^2 U_1\) over \(\mathbb Q_2\), as \(U_2\) has
no fixed space. The intersection of that fixed space
with the exterior-square lattice is saturated, and its
rank is the dimension of that space. Its reduction
modulo two therefore lies in the kernel of \(\beta\)
with the same dimension.

If \(u\) is the multiplicity of \(-1\) on \(U_1\)
and \(v\) the multiplicity of each root of \(X^2+1\),
the rank of \(A_1\) is \(d=u+2v\). The fixed space of
the exterior square has dimension \(\binom u2+v^2\),
by pairing eigenvalues with product one over a
splitting field. Thus the commutator map satisfies
\[
  \dim\ker\beta\ \ge\ \binom u2+v^2
  \ \ge\ d^2/6-d/2.
\]
The last inequality uses
\((u+2v)^2\le 6(u^2/2+v^2)\).
In particular, bounded kernel in the commutator map
forces bounded rank of \(B/Z(B)\) in sufficiently
large precision, a stronger constraint than merely a
cubic displacement on the exterior module.

For an injective \(\beta\), the bound in terms of \(u,v\)
forces \(v=0\) and \(u\le1\). Thus a genuinely nonabelian
class-two \(B\) with injective reduced commutator map and
these high exponents cannot occur in a fixed-size
shifted-quartic cover: rank at most one for \(B/Z(B)\)
would make that quotient cyclic, forcing \(B\) abelian.

More generally, suppose both the kernel and cokernel
dimensions of \(\beta\) are bounded, and \(C_F(B)\le B\).
Then \(F\) descends uniformly in this high-precision case.
The bound above controls the rank of \(A_1\); the cokernel
bound then controls the rank of \(A_2\). The joint action
of \(F/B\) modulo two has bounded order. In each of the
two integral matrix actions, the congruence-kernel
theorem applies to its image, since a quotient of a
shifted-quartic cover is again such a cover. The kernel
of reduction in the joint image is a subgroup of the
product of those two kernels and has uniformly bounded
derived length.

The remaining kernel in \(F/B\) acts trivially on both
\(B/Z(B)\) and \(Z(B)\). Automorphisms of \(B\) with this
property form an abelian group: for such an automorphism
\(\phi\), the map \(bZ(B)\mapsto b^{-1}\phi(b)\) is a
homomorphism into \(Z(B)\), and composition adds the
homomorphisms. Hence the commutator subgroup of the
preimage of this kernel lies in \(C_F(B)\le B\), and
the kernel in \(F/B\) is abelian. Finally \(B\) itself
has derived length at most two. A factorial power
enters the preimage of the joint congruence kernel,
and a bounded number of iterates of the cover operator
then gives one.

### Powerful normal 2-sections with constant power-layer ranks

The congruence-kernel theorem gives uniform derived length
for a finite uniform powerful 2-group appearing as a normal
section in a shifted-quartic cover. Here finite uniform
means that all nontrivial successive power layers have the
same rank. No lift of the section or of its automorphisms
to a uniform pro-2 group is required.

In detail, let \(F\) have a cover by \(r\) shifted quartics
and let \(P\lhd F\) be finite powerful of exponent \(2^n\).
Write \(P_j=P^{2^j}\), so \(P_n=1\). Use the standard power
and commutator properties
\[
  (P_a)^{2^b}=P_{a+b},\qquad
  [P_a,P_b]\le P_{a+b+2}.
\]
In particular each \(P_j/P_{j+1}\) is elementary abelian.
Suppose the orders of these factors are constant for
\(0\le j<n\). The \(2^k\)-power map from \(P_j/P_{j+1}\)
to \(P_{j+k}/P_{j+k+1}\) is then bijective when \(j+k<n\).
Indeed the squaring maps are homomorphisms by the commutator
bound and are surjective because the next subgroup is
generated by squares.
[Dixon–du Sautoy–Mann–Segal, Analytic Pro-p Groups, Chapter 2](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/ddsms.pdf#page=64)

We also have, for \(y\in P_j\),
\[
  (xy)^{2^k}\equiv x^{2^k}y^{2^k}\pmod{P_{j+k+1}}.
\]
For \(k=1\) this follows by collecting the commutator
in \(P_{j+2}\). In the induction step the previous error
squares into \(P_{j+k+2}\) and its commutators with the
other terms lie there too. Collecting \(x^{2^k}\) and
\(y^{2^k}\) introduces a commutator in \(P_{j+2k+2}\),
which is also contained in \(P_{j+k+2}\).
Thus equality \(x^{2^k}=z^{2^k}\) implies
\(xP_{n-k}=zP_{n-k}\): otherwise write \(z=xy\) with
\(y\in P_j\setminus P_{j+1}\), \(j<n-k\), and use
injectivity on the \(j\)-th layer to contradict equality.

Set \(k=\lfloor n/2\rfloor\) and \(A=P_k\). This group
is abelian because \(P_{2k+2}=1\), and homocyclic of
exponent \(2^{n-k}\) since its successive power layer
ranks are constant. The characteristic subgroup \(A\)
is normal in \(F\), so conjugation gives a matrix
action of \(F\) on \(A\). Its image inherits the quartic
cover. The image of \(P\) acts trivially modulo four
on \(A\), because \([P,A]\le P_{k+2}=A^4\).
The congruence-kernel theorem bounds the derived length
of \(P/C_P(A)\) solely by \(r\).

If \(x\in C_P(A)\) and \(y\in P\), then
\((xyx^{-1})^{2^k}=y^{2^k}\). The root congruence proves
\([x,y]\in P_{n-k}\). In particular
\(C_P(A)'\le P_{n-k}\), and \(P_{n-k}\) is abelian.
Thus the centralizer adds at most two derived steps,
giving the required uniform bound for \(P\) and hence
descent by the fixed cover operator \(Q\).

This covers finite power quotients \(U/U^{2^n}\)
of uniform pro-2 groups at all fibre densities implied
by a bounded cover, and avoids the earlier assumption
of compatible automorphism lifts. More generally, if
the power-layer ranks of \(P\) have only \(t\) distinct
nonzero values, split the power series into its \(t\)
constant plateaus. The ranks are nonincreasing by
the surjective squaring maps. Each plateau
\(P_a/P_b\) is a normal uniform powerful 2-subgroup
of the covered quotient \(F/P_b\). It therefore has
the same bound on derived length. Adding the bounds
over the plateaus gives uniform descent whenever \(t\)
is bounded, irrespective of total exponent or rank.

There is also a bound if the initial plateau has length
\(a\) and \(n/a\) is bounded, even when the remaining
number of plateaus is unbounded. The quotient \(P/P_a\)
is uniform and normal in \(F/P_a\), so the preceding
argument bounds its derived length. The remaining
subgroup \(P_a\) has bounded derived length by the
commutator-depth inequality: after \(j\) derived
steps it lies in \(P_{2^j a}\). Thus the number of
steps needed depends only on \(n/a\). This handles
power series whose first constant-rank portion reaches
a fixed proportion of the exponent depth, without
requiring a uniform pro-2 lift.

### Congruence descent in finite rings with additive torsion

The congruence-kernel theorem extends to finite unital
rings \(R\) whose additive groups are 2-groups, without
assuming that the additive cyclic factors have equal
exponents. More precisely, if a subgroup of \(R^\times\)
is covered by \(r\) shifted quartics, and \(L\) is a
subgroup of \(1+4R\) normalized by the shifts, then
\(L\) has bounded derived length in terms of \(r\).

Write \(R[2^v]\) for the two-sided ideal of elements
killed additively by \(2^v\). In a ring of additive
exponent \(2^n\), quotienting by this ideal lowers
the exponent depth by \(v\), and successive such
quotients add the losses. The proof first kills all
third derived words in a quotient obtained by
losing at most \(n-c(r)n\) bits, for \(n\) sufficiently
large in terms of \(r\).

The formal log and exponential are valid on \(1+4R\)
and \(4R\). For instance, writing a displacement as
\(4Y\) makes the coefficient \(4^k/k\) in its log
integral with valuation at least two. Changing \(Y\)
by a vector killed by four does not affect the result.
The exponential works the same way, using \(4^k/k!\).
The usual identities specialize from the integral
series in the chosen scaled variables. Throughout,
a rational coefficient of valuation \(-v\) applied to
an expression already known to be zero only implies
that the resulting integral term is killed by \(2^v\).
This is the loss tracked by the ideals \(R[2^v]\).

First do the density interpolation on cyclic powers.
For a fixed \(X\in L\), one shift \(s\) succeeds for
at least \(1/r\) of the integers \(0\le t<2^n\).
The word \((X^t s)^4\) is the value of an integral
linear map on \(M^t\) with \(M=X^{\otimes4}\)
in the tensor ring over the scalar ring. This tensor
ring also has depth at most \(n\), and \(M\in1+4R^{\otimes4}\).
Choose the dense residue class and the interpolation nodes
of the matrix proof, with its constants \(C,a=2C,D\).
The degree-\(D\) truncation in the binomial polynomial
agrees with the original function at integer arguments
because the tail, in \(2^{(a+2)(D+1)}R\), is zero.
Clear the Lagrange denominators at the chosen nodes:
\(2^{CD}\) kills the error on the whole residue class.
This follows from the interpolation identity on the
formal polynomial coefficients, whose scalar denominators
are cleared by that power. Quotient by \(R[2^{CD}]\);
the whole residue class now passes exactly and the
remaining exponent depth \(N=n-CD\) is at least \(n/2\).

To extrapolate to all powers, use the \(2^a\)-th root
series in \(Z=M^{2^a}-1\), just as for integral matrices.
For any exponent \(t\), one can equally use
\(Z=(M^t)^{2^a}-1\). Finite differences annihilate
every positive-degree term before its scalar binomial
coefficient is applied. The actual integral term at
degree \(k\) is therefore killed by \(2^{(a+1)k}\).
It is also in \(2^kR\), hence killed by \(2^{N-k}\).
These assertions hold after the integral linear map
and after multiplying by the fixed residue representative.
The maximum of \(\min((a+1)k,N-k)\) is at most
\(N(a+1)/(a+2)\). Quotienting by the corresponding
annihilator ideal makes all powers pass, leaving
precision at least \(N/(a+2)\) up to rounding.
The losses are uniform in \(X\) and its selected shift,
so use the same two ideals for all of them.

With the remaining exponent depth denoted by \(p\),
put \(j=\lfloor p/2\rfloor\). Substituting \(X^{2^j}\)
in the exact projected norm equation gives
\(2^jN_s(\log X)=0\) by the first-order expansion.
The remainder vanishes because its depth is at least
\(2j+3\). Quotient by the annihilator of \(2^j\).
There each logarithm has one norm that vanishes.
To extend to any additive sum of logs, use the same
rescaling once more: a product of the corresponding
\(2^{j'}\)-th powers has log equal to \(2^{j'}\) times
the sum, with vanishing remainder, for \(j'\) half
the current exponent depth rounded down. Kill the
resulting \(2^{j'}\)-torsion. One norm now vanishes on
at least \(1/r\) of the additive log span. Its kernel
has index at most \(r\), so its image is killed by
\(2^{\lfloor\log_2r\rfloor}\). Quotienting by this
annihilator makes the selected norm zero throughout
the log span.

Let the current exponent depth be \(N\). To extend
to Lie brackets, take the log of a bracket word
curve \(W(t)\) as in the matrix proof. Its degree-\(m\)
coefficient is in \(2^{m+1}R\); the proof by expanding
the exponentials and logarithm works in the scaled
variables just described. After substituting \(t=4u\)
and truncating at \(D=\lfloor N/3\rfloor\), all the
node values of the norm at \(u=0,\ldots,D\) vanish.
Clearing denominators proves that the coefficient of
the original norm at degree \(m\le D\) is killed by
\(2^{D+2m}\). Its natural depth also kills it by
\(2^{\max(N-m-1,0)}\), which applies to \(m>D\) as well.
Hence every coefficient is killed by a power with
exponent at most \(7N/9\), up to rounding. Quotient by
that annihilator. The norm is now zero on the entire
Lie ring generated by the logs, because each bracket
monomial is the leading coefficient of its log curve.

The same formal \(\mathbb Z/4\)-grading argument over
the scalar extension by \(i\) gives \(4^9\) times the
third derived Lie ring equal to zero. This argument
does not divide by four. Kill the \(2^{18}\)-torsion.
In the resulting ring the third derived Lie words
are exactly zero. Finally the log of a third derived
group word has, at degree \(m\), natural depth \(m+1\)
and the formal Lie expression in that third derived
Lie ring with denominator loss at most \(2(m-1)\).
Clearing these denominators makes the coefficient
zero, so its additive order divides both
\(2^{2(m-1)}\) and \(2^{\max(N-m-1,0)}\), where \(N\) is the
current exponent depth. The bound is at most \(2^{2N/3}\).
Kill this torsion as well; the third derived group
word is now one. All depth losses above leave a fixed
positive proportion of the original depth for large
enough \(n\). This proves the claimed bound in the
annihilator quotient.

Apply that result to the images of the covered group
and of \(L\) in every ring \(R/2^jR\). For some
\(\epsilon(r)>0\), the displacement \(g-1\) of every
\(g\in L^{(3)}\) has, in this quotient, additive order
at most \(2^{j-\lceil \epsilon j\rceil}\) whenever
\(j\) exceeds a bound depending on \(r\). The bound
holds throughout \(L^{(3)}\), since it holds on its
word generators modulo a two-sided annihilator ideal.
For smaller \(j\), one still has \(g-1\in4R\).

Choose an additive cyclic decomposition of \(R\).
On a component of length \(n_i\), take \(j=n_i\):
the displacement on this component is divisible by
\(2^{\lceil\epsilon n_i\rceil}\). Shrink \(\epsilon\)
if needed to cover the shorter components using membership in $4R$. In a product of \(m\) such
displacements, expand by additive components. A term
from components of lengths \(n_1,\ldots,n_m\) carries
at least \(2^{\epsilon\sum_i n_i}\) as a scalar
factor. The product of the unscaled components has
additive order at most \(2^{\min_i n_i}\), because
each scalar annihilator can be applied on its own
factor. Thus every such product is zero as soon as
\(m\epsilon\ge1\). The additive span of the
displacements \(g-1\) of \(L^{(3)}\) is a
multiplicatively nilpotent subring of bounded index
of nilpotence, by \((g-1)(h-1)=gh-g-h+1\).
The group \(1+\) that subring has bounded nilpotency
class by the usual commutator filtration by its
powers. This supplies the remaining uniform derived
steps and proves the finite-ring claim.

For a mixed-exponent finite abelian 2-group \(A\), take
\(R=\operatorname{End}(A)\). The subgroup \(1+4R\)
consists exactly of automorphisms acting trivially on
both \(A/4A\) and \(A[4]\). One direction follows
immediately by writing the displacement as four times
an endomorphism. For the converse, choose cyclic
coordinates of orders \(2^{n_i}\). A matrix entry from
coordinate \(j\) to \(i\) of a displacement is already
divisible by \(2^{\max(n_i-n_j,0)}\) to define a
homomorphism. Trivial action on \(A/4A\) imposes depth
at least two; killing \(A[4]\) imposes depth at least
\(n_i-n_j+2\) if \(n_j\ge2\), and makes the entry zero
if \(n_j<2\). Together these are exactly the conditions
for the entry to be four times an endomorphism entry.
Thus the joint kernel of the two exponent-four actions
has uniformly bounded derived length under a shifted
quartic cover, independently of the exponents and
ranks of \(A\).

### Only the head and the socle of a mixed abelian module remain

Let \(A\) be any finite abelian 2-group and \(G\le\operatorname{Aut}(A)\)
have a bounded shifted-quartic cover. The joint kernel \(J\)
of the actions on \(A/2A\) and \(A[2]\) has uniformly
bounded derived length in terms of the number of shifts.

Indeed, an element acting trivially on \(A/2A\) also fixes
\(2A/4A\) pointwise, by multiplication by two. Its action
on \(A/4A\) therefore lies in the abelian subgroup acting
trivially on the subspace \(2A/4A\) and on its quotient.
Here the differences from the identity are additive maps
from that quotient to the subgroup, with pairwise zero
products. Likewise an element fixing \(A[2]\) pointwise
acts trivially on \(A[4]/A[2]\), by multiplication by
two into \(A[2]\). Its action on \(A[4]\) belongs to an
abelian subgroup for the same reason. Thus \(J\) has an
abelian quotient by the joint kernel of the two
exponent-four actions. The finite-ring theorem bounds
the derived length of the latter kernel.

For a powerful \(P\lhd F\), acting on a deep abelian
power subgroup \(A=P_k\), the action of \(P\) on
\(A/2A\) is already trivial by \([P,P_k]\le P_{k+2}\).
It is therefore enough, to bound \(P/C_P(A)\), to
bound the derived length of the action on \(A[2]\).
The natural height filtration on \(A[2]\) is
\[
  W_j=A[2]\cap 2^j A.
\]
The inner action of \(P\) has
\((g-I)W_j\subseteq W_{j+2}\): write
\(w=2^j a\) in \(W_j\) and use \((g-I)a\in4A\).
With a bounded number of distinct heights this already
gives a bounded-derived-length action by the
unitriangular commutator bound. It gives no such
uniform bound when the heights are arbitrarily numerous.

### The torsion action can have unbounded exponent in a two-shift cover

Let \(A_0=\bigoplus_{j=1}^{d}\mathbb Z/2^{2j}\mathbb Z\)
with generators \(e_j\), and let \(T(e_j)=4e_{j+1}\)
for \(j<d\), \(T(e_d)=0\). This is an endomorphism,
and \(U=I+T\) is invertible. Let \(B=A_0\oplus A_0\)
and let \(c\) of order \(2^{2d}\) act by \(U\) and
\(U^{-1}\) on the two summands. This action is
well-defined: \((I+T)^{2^{2d}}=I\) by the binomial
expansion, since \(T^i\) contributes a factor \(4^i\)
in coordinates and
\(v_2\binom{2^{2d}}{i}\ge 2d-v_2(i)\).
Set \(P=B\rtimes\langle c\rangle\). It is powerful,
because \([P,P]\le4B\le P^4\), and its exponent is
\(2^{2d}\) by the power-basis property for
powerful groups. It is also metabelian.

Extend by \(s\) of order four, acting on \(B\) by
\((u,v)\mapsto(-v,u)\) and inverting \(c\).
These actions are compatible because that quarter
turn interchanges the \(U,U^{-1}\) blocks by
conjugation. In \(F=P\rtimes\langle s\rangle\),
an element of either odd \(s\)-coset squares to
an element of \(B s^2\). The action of \(s^2\)
on \(B\) is inversion, so its fourth power is one.
The fixed shifts \(1,s\) cover \(F\).

Take the deep abelian subgroup \(A=P_d\).
In its first copy of \(A_0\), for each \(j\) with
\(2j-2\ge d\), the elements
\(f_j=2^{2j-2}e_j\) lie in \(A[4]\) and have order
four. We have \(T(f_j)=f_{j+1}\) with zero at the end.
The doubles \(2f_j\) lie in \(A[2]\) and give a
Jordan block for \(c\) of length
\(d-\lceil(d+2)/2\rceil+1\). Its order is the least
power of two at least that length. Thus the image
of \(P\) on \(A[2]\) has unbounded exponent even for
two shifted quartics. This action is cyclic in the
example, so the example does not obstruct a bound
on derived length. It rules out killing the torsion
action by a single uniformly bounded ordinary power.

### A characteristic abelian action controls every normal 2-section up to a bounded-derived kernel

Let \(P\lhd F\) be any finite 2-group in a finite group
with an \(r\)-shift quartic cover. Thompson's critical-subgroup
theorem gives a characteristic \(C\le P\) with
\[
  C/Z(C)\text{ elementary abelian},\qquad
  [P,C]\le Z(C),\qquad C_P(C)=Z(C).
\]
Put \(A=Z(C)\), which is normal in \(F\).
Then \(C_P(A)\) has derived length at most two.
In fact each of its elements induces on \(C\)
an automorphism fixing \(A\) pointwise and acting
trivially on \(C/A\). These automorphisms form
an abelian group: the map \(cA\mapsto
c^{-1}\alpha(c)\) is a homomorphism to \(A\),
and composition adds these homomorphisms.
The kernel of the action on \(C\) is \(A\)
by the critical-subgroup theorem.
[Thompson's critical-subgroup theorem, as stated by González-Sánchez and Weigel](https://arxiv.org/pdf/1210.1564#page=5)

The image of \(F\) on \(A\) inherits the shifted-quartic
cover. Its joint kernel on \(A/2A\) and \(A[2]\)
has uniformly bounded derived length by the
mixed-abelian-module result above. Consequently the
kernel of the action of \(P\) on these two elementary
abelian modules has uniformly bounded derived length
as well, with just the two additional steps from
\(C_P(A)\). Thus every normal 2-section can be
reduced to the image of its action on the head and
socle of the center of a critical subgroup. No
powerfulness or homocyclicity assumption is needed
for this reduction. The image is a normal 2-group
in the corresponding action image of \(F\), which
inherits the cover.

There are two natural subspaces on which the image
of \(P\) acts trivially. In \(A/2A\) this includes the
image of \(C^2\): every \(c\in C\) is conjugated by
\(P\) to \(cz\) for some \(z\in A\), and its square
changes by \(z^2\). In \(A[2]\) it includes \(C'\),
because all commutators of two elements of \(C\)
are unchanged by multiplying the inputs by central
elements. The containment \(C'\le A[2]\) follows
from \(C^2\le A\) and the class-two commutator formula.
If both subspaces have bounded codimension in their
respective modules, the full action image of \(P\)
on the two modules has bounded derived length.
Indeed its image on the two small quotients is a
2-group of bounded order, and the subgroup fixing
each fixed subspace and its quotient is abelian.
This yields uniform positive descent across \(P\)
in the bounded-codimension case by the cover operator.

### Monomial actions on mixed abelian sections descend without a large exponent

A finite 2-group generated by permutations each moving at
most \(b\) points has all its orbits of size at most \(b\)
when \(b\ge1\). To see this, restrict to a transitive orbit
and suppose its size exceeds \(b\). Let \(2^e\) be the largest
power of two at most \(b\). In a finite 2-group a point
stabilizer can be extended along a chain of subgroups of
successive index two to the whole group. The intermediate
subgroup giving blocks of size \(2^e\) defines a nontrivial
invariant block system. Moving a block moves at least two
blocks, hence at least \(2^{e+1}>b\) points. Thus every
generator fixes every block setwise, contrary to transitivity.
Faithfulness embeds the group into a product of symmetric
groups of degree at most \(b\), so its derived length is
bounded solely by \(b\). The same conclusion is immediate
for the trivial support bound zero.

Now let \(F\) have a cover by \(r\) shifted quartics, let
\(P\lhd F\) be a finite 2-group, and let \(A\le P\) be
abelian normal in \(F\). Suppose \(F\) acts monomially
on a fixed cyclic decomposition of \(A\): it permutes
the cyclic factors, multiplying each by a unit.
The factor orders can vary. Denote by \(H\) the image of
\(P\) on the factors, a normal 2-group in the corresponding
permutation image of \(F\).

For every \(h\in H\), choose a lift \(g\in P\).
Some shift hits at least \(1/r\) of the abelian coset
\(Ag\), so its target coset has quartic norm image of
order at most \(r\). Write \(s\) for the action of
that shift on the factors. A passing element implies
\((hs)^4=1\). Each four-cycle of \(hs\) contributes
at least two values independently to the norm image:
one output coordinate on the cycle uses distinct input
coordinates with unit coefficients, and disjoint cycles
do not interact. Thus \(hs\) has at most
\(\ell=\lfloor\log_2r\rfloor\) four-cycles. Its square
has support at most \(4\ell\).

Choose one shift \(s\) selected for at least \(1/r\) of
\(H\), and a passing \(a=h_0s\) in its permutation coset.
For each of those \(b=hs\), we have \(b^2a^{-2}\in H\)
by normality and its support has size at most \(8\ell\).
Let \(D\) be the subgroup of \(H\) generated by all its
elements with support size at most \(8\ell\); this is
invariant under the ambient permutation image. The
preceding orbit argument bounds the derived length of
\(D\). In the quotient by \(D\), the chosen elements
satisfy \(b^2=a^2\). Writing \(b=ua\), we obtain
\(aua^{-1}=u^{-1}\). Thus conjugation by \(a\) inverts
at least \(1/r\) of \(H/D\), by the equal sizes of
the quotient fibres. Bors bounds the derived length
of this 2-group. This gives a uniform bound for \(H\).
[Bors, Theorem 1.1.3(1)](https://arxiv.org/abs/1601.04311)

The diagonal kernel of a monomial action is abelian,
so the same conclusion holds for the full action image
\(P/C_P(A)\). In particular, if \(A\) is the center
of a Thompson critical subgroup of \(P\), the centralizer
adds at most two derived steps. Thus a monomial action
on that critical center gives uniform positive descent
across \(P\) with no assumption on the rank, the
individual exponents, or the largest orbit of the
factor permutation action.

The monomial hypothesis can be broadened to permuted
abelian blocks of bounded rank. If \(F\) permutes a
direct-sum decomposition of \(A\) into abelian groups
of rank at most \(d\), the same four-cycle argument
works on the blocks: one input block maps isomorphically
onto the output block in that norm coordinate. Every
nontrivial four-cycle therefore contributes at least
two values independently. The bounded-support
argument bounds the derived length of the block
permutation image of \(P\).

The remaining subgroup fixes all the blocks. Its
action on \(A/2A\) and \(A[2]\) is block diagonal, so
the action there embeds in a product of general linear
groups over \(\mathbb F_2\) of degree at most \(d\).
Its derived length is bounded because it is a
2-group. Its joint kernel on those two modules
has bounded derived length by the mixed-abelian
congruence theorem, applied to the full action image
of \(F\), which inherits the cover. Thus
\(P/C_P(A)\) has a uniform bound without any constraint
on the individual exponent lengths within a block.

The extension also works with a bounded-length
\(F\)-invariant filtration of \(A\) whose quotients
each have such a permuted block decomposition.
On every layer the affine norm image has size at
most \(r\) on the selected coset, since it is a
subquotient of the norm image on \(A\).
Apply the argument on each layer. The resulting
product of bounded-derived-length action images
has the same bound on derived length. The kernel
of all the layer actions is unitriangular in the
filtration and adds at most
\(\lceil\log_2 h\rceil\) derived steps for a filtration
of length \(h\). This only uses that a commutator
of filtration-lowering maps of depths \(i,j\)
lowers filtration by at least \(i+j\); the layers
need not split in \(A\).

### Many size-three Jordan blocks can be necessary in passing shifts

Let \(V_n\) be the kernel of coordinate sum on
\((\mathbb Z/2^n\mathbb Z)^4\), with \(\alpha\)
cyclically permuting the four coordinates. Its
quartic norm is zero and its reduction modulo two
has one Jordan block of size three. On
\(A=V_n^{\oplus m}\) use this action on every copy,
and let \(F=A\rtimes\langle s\rangle\) with
\(s\) acting by \(\alpha\). Both odd \(s\)-cosets
have full quartic fibre, so \(1,s\) cover \(F\).

For every shifted test sending the input coset \(A\)
to an even \(s\)-coset, the action is the identity
or \(\alpha^2\) on each copy. In both cases it has a
primitive fixed vector: for \(\alpha^2\) use the
alternating vector \((1,-1,1,-1)\). The norm maps
it to four times itself, giving at least \(2^{n-2}\)
values, so the passing fraction on \(A\) is at most
\(2^{2-n}\). For \(r<2^{n-2}\), a cover of \(A\)
by \(r\) shifted tests must therefore use an odd
shift. Moreover any shift with passing density at
least \(1/r\) on \(A\) must be odd. Such a shift
has \(m\) size-three blocks modulo two and its
square has displacement of rank \(m\).
Thus the number of these blocks cannot be bounded
even by choosing an economical cover or choosing
a different dense test. The group is metabelian,
consistent with the bounded-rank-block theorem.

### Exterior-square descent does not require large exponents

In the common-shift argument on abelian sections, the
image of the quartic norm has order at most \(r\)
before reduction. Its rank on any elementary abelian
subquotient is therefore at most
\(\ell=\lfloor\log_2r\rfloor\), even when it does not
vanish. This suffices for an exterior-square argument.

More precisely, suppose \(P\lhd F\) is normal
and \(B\le P\) is normal in \(F\). Let \(V\) be a
characteristic-two module for \(F/B\), and assume
a quotient of \(\Lambda^2 V\) with kernel dimension
at most \(b\) occurs on one of the abelian normal
sections inside \(B\) centralized by \(B\).
Then the image \(H\) of \(P\) on \(V\) has either
a normal solvable subgroup of uniformly bounded index
and derived length, or uniformly bounded exponent.
The bounds depend only on \(r,b\).
The same statement holds if the tensor square replaces
the exterior square.

For each \(h\in H\), choose a lift \(g\in P\) and a
shift that passes densely on \(Bg\). Its chosen
shifted action \(U\) on \(V\) has fourth power one.
On the stated section the norm rank is at most \(\ell\),
so on the full exterior or tensor square it is at
most \(\ell+b\). If \(U\) has a block of size four,
that block is the regular module of the cyclic
group of order four. Its tensor with any module of
dimension \(j\) is a direct sum of \(j\) regular
modules: on the cyclic basis, the change
\(e_i\otimes v\mapsto e_i\otimes U^{-i}v\)
removes the action on the second factor.
The norm on this tensor therefore has rank \(j\).
In the exterior square, crossing a fixed size-four
block with all the other blocks gives total norm
rank at least \(\dim V-4\). In the tensor square
it gives at least \(\dim V\), including the self pair.
Hence any selected action with a size-four block
has rank of \(U-I\) at most \(\ell+b+4\).

If there is no size-four block but there is a size-three
block, the exterior-square calculation above gives
rank of \(U-I\) at most \(\ell+b+2\). The same
bound applies in the tensor case, which includes
all cross-block summands used in the exterior bound.
Thus every selected action is an involution or one,
or has rank of \(U-I\) at most \(\ell+b+4\).

Choose one shift \(s\) selected for at least \(1/r\)
of \(H\). In its coset either at least \(1/(2r)\)
of the elements are involutions, or this fraction
has the rank bound. In the first case choose one
involution \(a\) there. Writing each other such
element as \(ua\) shows that conjugation by \(a\)
inverts at least \(1/(2r)\) of \(H\). Bors bounds
the index and derived length of the radical of \(H\).
In the second case choose one bounded-rank element
\(a\) in the coset and multiply by \(a^{-1}\) on
the right. This gives a density at least \(1/(2r)\)
of elements of \(H\) with displacement rank at
most \(2(\ell+b+4)\), by subadditivity of rank.
The earlier bounded-rank diameter argument gives
a subgroup of bounded index and bounded exponent,
and a factorial power through that index gives a
uniform exponent bound for \(H\).
[Bors, Theorem 1.1.3(1)](https://arxiv.org/abs/1601.04311)

In particular, for a class-two normal 2-subgroup \(B\)
that is self-centralizing in \(F\), the almost-free
commutator application extends to any exponents of
the two homocyclic sections \(B/Z(B)\) and \(Z(B)\).
Take \(P=F\), \(V=(B/Z(B))/2(B/Z(B))\), and use
the commutator pairing onto its image in \(Z(B)/2Z(B)\).
A bounded kernel gives the conclusion above for the
ambient image of \(F\) on \(V\). If the cokernel of
the pairing is bounded as well, the
kernel of the action on \(V\) fixes its commutator
image pointwise and has only a bounded-dimensional
remaining quotient on the center. The diagonal
quotient there has bounded order and the subgroup
fixing it is abelian. Finally, the mixed-abelian
congruence bound controls reduction on both
homocyclic sections, and central automorphisms
of \(B\) are abelian modulo its centralizer.
A common bounded power and the appropriate
iterates of \(Q\) therefore give the same descent
as before without the lower bound on the exponents.

### The quadratic square map can control the rest of the center

Suppose \(B\) is a normal class-two 2-subgroup and \(V=B/Z(B)\)
is elementary abelian. Put \(W=Z(B)/2Z(B)\). The map
\(q\colon V\to W\) taking a lift to its square modulo \(2Z(B)\)
is well-defined because changing the lift by a central element changes
its square by twice that element. Its polarization is the commutator
map modulo \(2Z(B)\). Both maps commute with the ambient action.

There is an equivariant linear map from the symmetric tensors
\(D(V)=(V\otimes V)^{\mathrm{swap}}\) to \(W\) carrying
\(v\otimes v\) to \(q(v)\). In a basis \(e_i\), send
\(e_i\otimes e_i\) to \(q(e_i)\) and
\(e_i\otimes e_j+e_j\otimes e_i\) to the polarized value at
\((e_i,e_j)\). The quadratic expansion shows that this prescription
works for every \(v\). The pure squares span \(D(V)\), since the
off-diagonal basis vectors are sums of pure squares, so the
prescription is basis-independent and equivariant. On the natural
submodule \(\Lambda^2 V\hookrightarrow D(V)\) given by
\(u\wedge v\mapsto u\otimes v+v\otimes u\), the map restricts
to the commutator pairing.

Under the self-centralizer hypothesis of the preceding argument,
a bounded kernel on the commutator pairing and a bounded codimension
of the **span of squares** in \(W\) suffice for the same diagonal
descent. The bounded commutator kernel gives the conclusion for the
action on \(V\). The kernel of that action fixes each \(q(v)\), hence
the entire span of squares pointwise. Its action on the quotient of
\(W\) by that span has bounded order. After taking the kernel of this
quotient action, the remaining action on \(W\) is abelian: a
difference from the identity maps the quotient into the span and
vanishes on the span, so products of two such differences vanish.
Reduction from \(Z(B)\) to \(W\) and passage through central
automorphisms then use the same congruence and centralizer steps.

This removes the bounded-cokernel requirement on the commutator
pairing in the elementary-abelian quotient case. For instance, take
the class-two group with independent central involutions \(z_i\) and
\(z_{ij}\), generators \(x_i\) satisfying \(x_i^2=z_i\), and
\([x_i,x_j]=z_{ij}\) for \(i<j\). It can be built on the set
\(V\times W\) with multiplication given by a bilinear cocycle
whose diagonal coefficients are \(z_i\) and whose strictly upper
triangular coefficients are \(z_{ij}\). For \(\dim V\ge 2\)
the commutator pairing has zero radical, so \(W\) is the center.
The pairing is injective and has cokernel of dimension \(\dim V\),
while the squares span \(W\). Thus the relaxed diagonal criterion
includes groups with arbitrarily large commutator cokernel.

### Critical subgroups need not satisfy the square-span criterion

Let \(P=Q_8^m\times E\), where \(E\) is elementary abelian
of rank \(e\), and take \(F=P\). Every element has fourth
power one, so one shift suffices. Every characteristic
self-centralizing subgroup \(C\) of \(P\) is all of \(P\).
First \(Z(P)\le C\) because \(Z(P)\) centralizes \(C\).
Also the image of \(C\) in each quaternion factor modulo
its center is nonzero. Otherwise that whole quaternion
factor would centralize \(C\), contradicting
\(C_P(C)\le C\).

Write \(V=P/Z(P)=\bigoplus_i V_i\) with \(\dim V_i=2\).
A cyclic permutation of the three quaternion units gives
an order-three automorphism acting on \(V_i\) without
nonzero fixed vectors and fixing all other summands.
Apply that automorphism minus the identity to an element
of \(C/Z(P)\) whose \(i\)-th projection is nonzero.
The result is a nonzero vector supported entirely in
\(V_i\) and belongs to \(C/Z(P)\) by characteristicity.
Its orbit spans \(V_i\). Doing this for every factor
gives \(C/Z(P)=V\), hence \(C=P\).

The commutator pairing is onto the \(m\)-dimensional
quaternion center, with kernel dimension
\(\binom{2m}{2}-m\). The span of squares equals that same
quaternion center and has codimension \(e\) in \(Z(P)\).
Thus neither bound follows even for one shift and even
with freedom to choose the characteristic critical
subgroup. Here the conjugation action on the center
is trivial. A criterion for the general case needs to
account for how the ambient group acts on the parts of
the center missed by commutators and squares.

### Exact linear quartic covers occur on critical centers

Let \(V\) be an elementary abelian 2-group, let
\(G\le\operatorname{GL}(V)\), and let \(H\lhd G\) be a
2-subgroup. Use the diagonal action on \(A=V^m\) and form
\(F=A\rtimes G\) and its normal 2-subgroup \(P=A\rtimes H\).
Consider the following condition on \(r\) elements \(s_i\) of \(G\):
for every \(g\in G\), some \(t=s_i g\) satisfies \(t^4=1\) and
\((t-I)^3=0\) on \(V\). If the condition holds, the lifts \((0,s_i)\)
give an \(r\)-shift quartic cover of \(F\) for every \(m\).

Conversely, if \(2^m>r\) and \(F\) has such a cover, its shift
projections \(s_i\) satisfy the condition. For fixed \(g\), a shift
with projection \(s_i\) either has \(t^4\ne1\) and never passes,
or has \(t^4=1\) and gives an affine equation on \(A\) whose linear
part is invertible precomposition of the norm
\(I+t+t^2+t^3=(t-I)^3\). This follows by expanding the fourth
power of \((a_i,s_i)(a,g)\). If that norm has positive rank on
\(V\), it has rank at least \(m\) on \(A\), so the shift passes
on at most a \(2^{-m}\) fraction of the fibre over \(g\).
The \(r\) shifts cannot cover that fibre without one zero norm
and fourth-power-one projection. Thus the exact norm condition
is forced, even when the shifts have nonzero translation parts.

Choose \(m\) also so that \(2^m>|H|\). Then \(A\) is the
unique abelian subgroup of \(P\) of largest order. Indeed,
an abelian subgroup projecting nontrivially to \(H\) meets
\(A\) inside the fixed space of some nonidentity \(h\) in
its projection. The action on \(V\) is faithful, so this
fixed space on \(A\) has index at least \(2^m\).
The order of the subgroup is then at most
\(|A|\,2^{-m}|H|<|A|\). The abelian subgroups projecting
trivially all lie inside \(A\). Hence \(A\) is characteristic
in \(P\). It is self-centralizing there by faithfulness,
and the critical-subgroup conditions hold with \(C=A\).
For this choice its square span and commutator subgroup
are zero, and the action on the critical center has image
exactly \(H\).

In particular, any derived-length bound for the critical-center
action must also bound \(H\) for these exact linear covers.
Conversely, an unbounded-derived-length family of such \(H\)
would obstruct that bound via the semidirect products just
constructed. This gives a test for a proposed bound entirely
in terms of matrices satisfying the cubic nilpotence condition.

### Faithful tensor factors force a derived-length bound in the exact model

Let \(G\) act on two nonzero characteristic-two modules \(U,W\).
Let \(H\lhd G\) be a 2-subgroup. Suppose the same \(r\) shifts
give the exact cubic-nilpotence condition on \(U\otimes W\):
for every \(g\) there is a \(t=s_i g\) with \(t^4=1\) in \(G\)
and \((t-I)^3=0\) on the tensor product. Write \(k_U,k_W\)
for the orders of the kernels of \(H\) on \(U,W\), respectively.
Then the derived length of the joint action of \(H\) on the
two factors is bounded in terms of \(r,k_U,k_W\). In particular
the bound depends only on \(r\) when both actions are faithful
on \(H\).

For a selected \(t\), a size-four block on either factor is
impossible: its tensor with a nonzero cyclic module is a sum
of regular modules for the cyclic group of order four, with
nonzero norm. Suppose next that there is a size-three block
on one factor and a nontrivial block on the other. Write \(X\)
and \(Y\) for the displacement operators on the two blocks,
extended to the tensor product. Then \(X^3=Y^3=0\) and
\[
  (X+Y+XY)^3=X^2Y+XY^2.
\]
On a tensor of the two generating vectors, the first term
is nonzero if \(X\) is the displacement on the size-three
block. The second is either zero or a different tensor basis
vector. This contradicts zero norm. Thus every selected
action is an involution on both factors, allowing order one,
or is the identity on at least one factor.

Choose one shift selected on at least \(|H|/r\) elements of \(H\).
In its coset, identity on \(U\) can occur at most \(k_U\) times
and identity on \(W\) at most \(k_W\) times, by taking differences
in \(H\). If \(|H|>2r(k_U+k_W)\), at least
\(|H|/(2r)\) elements of that coset have square one in the joint
action. Pick one such image \(a\). Multiplying the other images
by \(a^{-1}\) gives elements inverted by conjugation by \(a\).
The fibres of the map from the coset to its joint action image
all have the same size, so the resulting inverted proportion
there is at least \(1/(2r)\). Bors's inversion bound for finite
2-groups bounds the derived length of the joint action. In the
remaining case \(|H|\le 2r(k_U+k_W)\), order alone bounds that
length. [Bors, Theorem 1.1.3(1)](https://arxiv.org/abs/1601.04311)

This uses a full tensor-product section with exact vanishing.
A general critical center need not carry such a section.

### A dense displacement rank ball bounds derived length for 2-groups

Let \(K\) be a finite 2-group acting faithfully on a finite-dimensional
space \(V\) in characteristic two. Suppose every \(g\in K\) has
\(\operatorname{rank}(g-I)\le b\). Take a complete invariant flag
of \(K\) on \(V\), which exists because every nonzero module for a
finite 2-group in characteristic two has a fixed vector.

Starting at the bottom of the flag, take the shortest successive
interval on whose subquotient \(K\) acts nontrivially. Restart
at its upper endpoint and repeat, leaving a final interval with
trivial action. For each of the \(q\) nontrivial intervals, a
uniform random \(g\in K\) acts nontrivially with probability at
least \(1/2\), because the action kernel is proper. For any one
\(g\), the rank of \(g-I\) is at least the sum of its ranks on
these disjoint intervals: in a basis adapted to the flag the
matrix is block triangular, and independent columns from each
diagonal block stay independent by projecting to the highest
block first. Taking expectations gives \(q\le 2b\).

Each shortest nontrivial interval splits into two intervals with
trivial action. The part before its last step is trivial by
minimality, and the last step has dimension one. Including the
final trivial interval, the result is a flag of length at most
\(4b+1\) whose successive quotients are fixed pointwise by \(K\).
The displacement of every \(g\) lowers that flag by one step.
The commutator filtration of the flag-lowering endomorphism
algebra gives nilpotency class at most \(4b\).

Now suppose only a fraction \(\delta>0\) of \(K\) has displacement
rank at most \(b\). The rank ball \(S\) is inverse-closed and
contains the identity. Its generated subgroup has index at most
\(1/\delta\) in \(K\), and every element of that subgroup is a
product of at most \(\lceil 3/\delta\rceil\) elements of \(S\).
Indeed, along a longest shortest path from the identity in its
Cayley graph, the translates of \(S\) centered every third step
are disjoint. Counting them bounds the length of the path.
Rank subadditivity now gives a uniform rank bound throughout
\(\langle S\rangle\). The flag argument bounds its nilpotency
class. The subgroup is normal because rank is invariant under
conjugation, so the quotient of bounded order gives a bound for
the derived length of \(K\) in terms of \(b,\delta\).

This strengthens the earlier exterior-square and tensor-square
descent on normal 2-group images. Their bounded-rank branch
now bounds derived length as well as exponent. The inversion
branch already bounds derived length for a 2-group. Thus the
full derived-length conclusion holds for such images with a
bounded-dimensional kernel in the exterior or tensor section
and with bounded-rank quartic norm there. In the class-two
application it can be used on the image of the normal 2-subgroup
itself, while the rest of the ambient action still follows the
earlier two-branch statement.

### A dense coset with bounded square displacement gives derived-length descent

Let \(H\) be a finite normal 2-subgroup of a linear group in
characteristic two, acting on \(V\). Suppose a subset \(S\) of
one coset of \(H\) has size at least \(\delta |H|\), and
\[
  t^4=1,\qquad \operatorname{rank}(t^2-I)\le b
  \quad\text{for all }t\in S.
\]
Then the image of \(H\) on \(V\) has derived length bounded
in terms of \(b,\delta\). We may work in the action image
and replace the coset representative by any \(a\in S\).
Since \(a^4=1\) and \(H\) is normal, \(\langle H,a\rangle\)
is a finite 2-group. Take a complete flag invariant under it.

Call an interval of the flag bad if at least half the elements
of \(S\) have nonzero square displacement on its subquotient.
Starting at the bottom, take the shortest bad interval and
restart at its upper endpoint, leaving one final interval
if no further bad interval exists. The sum of the ranks of
\(t^2-I\) on these disjoint intervals is at most \(b\) for
each \(t\), by block triangularity. Averaging over \(S\)
therefore bounds the number of bad intervals by \(2b\).
Each splits into two intervals that are good, meaning they
are below the threshold: the interval with the last step
removed is good by minimality, and the final one-dimensional
step is fixed by the 2-group. Together with the leftover
interval this gives a flag of length at most \(4b+1\)
whose subquotients are all good.

On a good subquotient, at least \((\delta/2)|H|\) elements
of the original coset have square one in the action.
Pick one such image \(u\). Multiplying these elements by
\(u^{-1}\) in the image gives an inverted subset of the image
of \(H\) under conjugation by \(u\). The quotient fibres in
the original coset have equal size, so the inverted proportion
of the image is at least \(\delta/2\). Bors's inversion theorem
bounds the derived length of the image on each good
subquotient. The kernel of the joint action on these
subquotients is unitriangular for the shortened flag and has
nilpotency class at most \(4b\). Combining the two bounds
proves the claim. [Bors, Theorem 1.1.3(1)](https://arxiv.org/abs/1601.04311)

For an elementary abelian critical-center section, the usual
dense shift selection bounds the number of size-four blocks
in a selected action: that number is its quartic norm rank.
The square displacement rank is the number of size-three
blocks plus twice the number of size-four blocks. Thus a
fixed positive fraction of selected actions with bounded
numbers of size-three blocks already suffices for descent.
Only that fraction is needed, and those actions can have
arbitrarily many size-two blocks. The remaining case requires
control of size-three blocks or another argument to bypass them.

### The shifted squares may have large rank if they are close to each other

The flag argument also works with a bound on the **mean
pairwise rank difference** of the shifted squares. Retain the
density and fourth-power hypotheses on \(S\) above and assume
only
\[
  \mathbb E_{t,u\in S}\operatorname{rank}(t^2-u^2)\le b,
\]
where the two draws are independent and uniform. Then the
derived length of the image of \(H\) is again bounded in terms
of \(b,\delta\).

Take the same complete flag, but call an interval bad if
the square images of two independent elements of \(S\)
differ on its subquotient with probability at least \(1/2\).
Block triangularity bounds the sum of ranks on disjoint
intervals by the full rank for each pair. The mean hypothesis
therefore bounds the number of greedy bad intervals by \(2b\).
Minimality splits each of them into two good intervals as
before, giving at most \(4b+1\) good subquotients.

On one good subquotient, let \(p_z\) be the proportion of
\(S\) with square image \(z\). Its collision probability is
\(\sum_z p_z^2>1/2\), so some square value has proportion
greater than \(1/2\). Choose \(u\) in its fibre and write
the other images in that fibre as \(hu\), with \(h\) in
the image of \(H\). The equality \((hu)^2=u^2\) gives
\(uhu^{-1}=h^{-1}\). Equal quotient fibres give inverted
density at least \(\delta/2\), so inversion and the
unitriangular kernel bounds apply as above.

In particular, suppose the squares on a positive fraction
of a shifted coset differ from one common operator by rank
at most \(b\). Rank subadditivity gives a mean pairwise bound
of \(2b\), even if the common operator has arbitrarily
large displacement. For example, take \(m\) copies of the
size-three characteristic-two Jordan block of order four
and let \(a\) act diagonally on them. In the coset
\(a\langle a^2\rangle\) both squares equal \(a^2\),
whose displacement rank is \(m\). The pairwise criterion
applies uniformly in \(m\).

### One exact shift can have uniformly dispersed square values

Let \(q=2^n\) and take the upper unitriangular group
\(H=\mathrm{UT}_3(\mathbb F_q)\) on \(V=\mathbb F_q^3\)
viewed over \(\mathbb F_2\). An element with upper entries
\(x,y,z\) in positions \(12,23,13\), respectively, has
square \(I+xyE_{13}\). Its displacement has cube zero,
and the action is faithful. Thus the exact linear cover
holds with one shift, the identity.

For a prescribed square value \(I+cE_{13}\), the number of
elements realizing it is \(q(q-1)\) if \(c\ne0\) and
\(q(2q-1)\) if \(c=0\). The free third coordinate accounts
for the factor \(q\). In any subset of density at least
\(\delta\) in \(H\), the largest square-value mass is
at most \(2/(\delta q)\). The same holds for any choice
of shift in \(H\) applied to a dense subset, since left
translation is a bijection. Two distinct squares differ by a
nonzero scalar times \(E_{13}\), of rank \(n\) over
\(\mathbb F_2\). For two independent uniform elements of the
subset the probability of equal squares is at most the
largest square-value mass. Thus the mean pairwise rank
difference is at least \(n(1-2/(\delta q))\), unbounded at
every fixed density.

This phenomenon occurs on a characteristic critical center
as well. Apply the exact-cover construction above with
\(G=H\) and \(m>3n\). The group \(P=V^m\rtimes H\)
has exponent dividing four and the one-shift cover, and
\(A=V^m\) is characteristic and critical in \(P\).
The action image on \(A\) is still \(H\), and the previous
rank difference is multiplied by \(m\).

Hence a dense bounded-rank cluster of shifted squares cannot
be deduced from the quartic cover alone, even for one shift.
Here all square values lie in an abelian central subgroup
of the action image. The example leaves open whether the
variation of shifted squares can be controlled after
factoring out a subgroup of bounded derived length.

### Square commutators can replace square differences

Retain the dense coset \(S\) of fourth-power-one elements
and the characteristic-two action above. Fix an integer
\(d\ge1\). It suffices to bound the mean displacement rank of
\[
  [t^2,h_1,\ldots,h_d],
\]
where the commutator is left-normed, \(t\) is uniform in
\(S\), and the \(h_i\) are independent and uniform in \(H\).
The resulting derived-length bound for the image of \(H\)
depends only on the rank bound, \(d\), and the density
of \(S\).

Indeed, pass to any invariant flag subquotient and write
\(L\) for the image of \(H\) there. Write \(Z_j(L)\) for
its upper central series, starting at \(Z_0(L)=1\).
If \(t^2\) does not centralize \(L/Z_{d-1}(L)\), the
probability of a nonidentity \(d\)-fold commutator is at
least \(2^{-d}\). For the first draw, the elements \(h\)
with \([t^2,h]\in Z_{d-1}(L)\) form the proper fixed
subgroup in the quotient, so at least half the draws
avoid it. A first commutator outside \(Z_{d-1}(L)\)
has the same property for the remaining \(d-1\) draws,
using the definition of the upper central series. This
proves the probability bound by induction.

Call a flag interval bad if its nonidentity commutator
probability, averaged over all draws, is at least
\(2^{-d-1}\). If the full mean rank is at most \(b\),
block triangularity bounds the number of greedy bad
intervals by \(2^{d+1}b\). As before, each splits into
two good intervals, since the final one-dimensional step
has trivial action. On each resulting good subquotient,
more than half of \(S\) have square action centralizing
\(L/Z_{d-1}(L)\). Their squares are in one coset of \(L\)
in the ambient action image. The quotient of two such
squares belongs to \(L\) and centralizes \(L/Z_{d-1}(L)\),
so it lies in \(Z_d(L)\).

Now pass to the ambient action quotient by \(Z_d(L)\),
which is normal there by characteristicity. The selected
squares all agree in this quotient. Taking differences
against one selected element gives the same positive
inverted proportion in \(L/Z_d(L)\) as in the
square-fibre argument. Bors bounds its derived length,
and \(Z_d(L)\) has nilpotency class at most \(d\).
Finally the kernel on the bounded-length flag is
unitriangular, giving the desired bound for the full
action of \(H\). In the dispersed \(\mathrm{UT}_3\)
example the rank hypothesis holds with \(b=0,d=1\)
because its squares are central. The quartic condition
alone has yet to yield this commutator rank bound.

### One exact shift does not bound first square commutators

In \(\mathrm{UT}_4(\mathbb F_2)\), write \(a,b,c\) for the
entries on the first superdiagonal. Take the subgroup \(K\)
defined by \(c=a+b\). It is a subgroup because the three
entries add under multiplication. For an element \(t=I+D\)
the only possible nonzero entry of \(D^3\) is \(abc\),
which is zero under this relation over \(\mathbb F_2\).
Thus the natural module has an exact one-shift cover.

The entries of \(t^2-I\) in positions \(13,24\) are
\(ab,bc\). For \(h\) with first superdiagonal
\((a',b',c')\), the commutator \([t^2,h]\) has only
an optional \(14\) entry above the diagonal, namely
\(ab c'+bc a'\). For either of the two first
superdiagonals giving \(b=1\), this is a nonzero
linear functional of \((a',b')\). Hence for half
of \(K\)'s elements \(t\), a uniform \(h\) gives
commutator displacement of rank one with probability
one half. For the other half it is always zero.

Take \(K^m\) on the direct sum of \(m\) natural modules.
This still has an exact one-shift cover. A uniform
\(t\) has a binomial \((m,1/2)\) number of coordinates
with \(b=1\). The proportion having fewer than \(m/4\)
such coordinates is at most \(4/m\) by Chebyshev's
inequality. In any subset of fixed density \(\delta>0\),
at least \(1-4/(\delta m)\) of the elements therefore
have at least \(m/4\) such coordinates. For each of
those elements the mean commutator displacement rank
over uniform \(h\) is at least \(m/8\), since ranks
add on the direct sum. This proves an unbounded mean
first square-commutator rank for every fixed density.
Changing the shift inside \(K^m\) just translates
the dense subset.

The \(14\) subgroup is central, so second square
commutators vanish in this family. The construction
therefore rules out obtaining the descent criterion
with \(d=1\) from exact cubic nilpotence alone and
leaves the iterated condition with \(d\ge2\) open.

### Exact one-shift covers allow square commutators of every depth

Let \(E\) be elementary abelian of rank \(d+1\), with
independent generators \(e_0,\ldots,e_d\), and put
\(R=\mathbb F_2[E]\). Use the affine action of
\(K=R^+\rtimes E\) on \(R\oplus\mathbb F_2\):
\[
  (r,e)(x,c)=(ex+cr,c).
\]
This action is faithful. Its displacement \(D\) satisfies
\(D^2(x,c)=(c(e-1)r,0)\) and \(D^3=0\), because
\((e-1)^2=0\). Thus every element passes the exact
one-shift condition.

The square of \((1,e_0)\), with \(1\) the unit of \(R\),
is translation by \(e_0-1\). Commuting a translation by
\(u\) with \((0,e_i)\) gives translation by \((e_i-1)u\),
since \(e_i\) is its own inverse. The iterated square
commutator with \((0,e_1),\ldots,(0,e_d)\) is therefore
translation by
\[
  (e_d-1)\cdots(e_0-1).
\]
This is nonzero: its expansion contains every distinct
element of \(E\) exactly once. Its displacement on the
affine module has rank one.

Fix \(d\) and take independent direct powers \(K^m\) on
the direct sums of their affine modules. For uniform \(t\),
the number of coordinates in which \(t=(1,e_0)\) is
binomial with mean \(m/|K|\). By Chebyshev's inequality,
the probability that fewer than \(m/(2|K|)\) coordinates
are of this form tends to zero as \(m\) grows. The same
holds after restriction to any subset of density at
least \(\delta>0\), since the exceptional probability
increases by at most \(1/\delta\). On each such coordinate,
independent uniform commutator inputs \(h_1,\ldots,h_d\)
have probability at least \(|K|^{-d}\) of giving the
displayed witness. Consequently the expected rank
on the entire module grows without bound for every
fixed density and fixed depth \(d\). Translation by a
shift inside \(K^m\) leaves the density argument unchanged.

This rules out a bound on iterated square-commutator
rank at any fixed depth, even under the exact one-shift
hypothesis. The group is metabelian, and all its square
commutators are translations in its abelian normal
subgroup. These examples therefore still allow control
through a normal subgroup of bounded derived length,
even when control by an upper central term fails.

### A universal module tests whether a quartic cover can be made cubic

Let \(G\) be finite and \(T\subseteq G\) consist of
fourth-power-one elements. In \(\mathbb F_2[G]\) put
\(n_t=1+t+t^2+t^3\) and let \(I_T\) be the two-sided
ideal generated by all \(n_t\) for \(t\in T\).
The left regular action on
\(M_T=\mathbb F_2[G]/I_T\) satisfies \((t-I)^3=0\) for
every \(t\in T\). Any representation with that condition
annihilates \(I_T\), so its group kernel contains
\[
  N_T=\{g\in G:1+g\in I_T\}.
\]
Conversely this is exactly the kernel on \(M_T\):
necessity follows by applying \(1+g\) to \(1+I_T\)
and sufficiency by the ideal property. Thus \(G/N_T\)
is the largest quotient of \(G\) detected by such
representations. In particular, if every \(g\) has \(s_i g\in T\) for some
shift \(s_i\) from the fixed list, one can test the corresponding cubic representation
constraint without guessing a module.

For linear algebra, take the conjugacy closure of
the order-four elements of \(T\). The binary span of
the indicators of all left cosets of their cyclic
subgroups is \(I_T\). Indeed, \(a n_t b=ab\,n_{b^{-1}tb}\),
and elements of order at most two have \(n_t=0\).
The kernel test asks which two-point indicators
\(\{1,g\}\) lie in this span. If \(G\) has exponent
four, one may take \(T=G\). A family of such groups
with unbounded derived length after quotienting by
\(N_G\) would give exact one-shift counterexamples to
a uniform bound on the critical-center action.

For example, the full \(\mathrm{UT}_4(\mathbb F_2)\)
has exponent four. Enumerating its 64 elements by their
six upper entries and eliminating the left-coset
indicators over \(\mathbb F_2\) gives rank \(49\).
Reducing \(1+g\) by that row basis gives a nonzero
remainder for every \(g\ne1\). Hence the resulting
15-dimensional cubic module is faithful. This also
shows that on some modules even the full exponent-four
group in the earlier example can act cubically. The
derived length of the universal quotients for the
free exponent-four groups remains to be determined.

### The universal cubic kernel starts in augmentation degree four

Let \(J\) be the augmentation ideal of \(\mathbb F_2[G]\),
and let \(I_T,N_T\) be as above. Since \(n_t=(t-1)^3\),
we have \(I_T\subseteq J^3\). Its image in \(J^3/J^4\)
is spanned by the cubes \(x_t^3\), where \(x_t\) is the
degree-one class of \(t-1\). Indeed, multiplication
on either side by an element of the group algebra acts
on these degree-three generators modulo \(J^4\) by
the scalar augmentation of that element.

The group-algebra coproduct \(g\mapsto g\otimes g\)
induces the graded coproduct for the augmentation
filtration. Each \(x_t\) is primitive in degree one.
The component of the coproduct of \(x_t^3\) in
bidegree \((2,1)\) is \(x_t^2\otimes x_t\), by the
binomial expansion in the tensor algebra. Multiplying
the two tensor factors recovers \(x_t^3\). By linearity,
the same composite is the identity on the span of
these cubes. Thus that span has zero intersection
with the primitive degree-three subspace.

If \(1+g\in I_T\), the class of \(1+g\) in \(J^3/J^4\)
is primitive, since the extra term in its coproduct
is \((1+g)\otimes(1+g)\), of filtration degree at
least six. It is also in the cube span, hence zero.
Therefore
\[
  N_T\ \le\ \{g\in G:1+g\in J^4\}.
\]
In particular, the universal cubic quotient retains
every element detected by the group algebra modulo
\(J^4\). An obstruction to faithfulness must come from
the fourth or a deeper dimension subgroup.

For a finite 2-group of exponent dividing four, the
Jennings dimension subgroup formula gives
\[
  D_4(G)=\gamma_4(G)\gamma_2(G)^2.
\]
Thus every such group of class at most three with
elementary abelian commutator subgroup has a faithful
universal cubic module. This includes all exponent-four
class-two groups: there \((xy)^4=x^4y^4[y,x]^6\),
so a commutator has order dividing both four and six,
and the central commutator subgroup is elementary abelian.
It also proves faithfulness for \(\mathrm{UT}_4(\mathbb F_2)\)
without elimination: its commutator subgroup has
entries only from the second superdiagonal onward,
and products of two such strictly upper triangular
displacements vanish. [Jennings' formula, Theorem 4.1](https://link.springer.com/article/10.1365/s13291-022-00249-5)

For the next graded step, work modulo \(J^5\).
Every element of \(I_T\cap J^4\) has degree-four class
generated by two types of terms:

1. Left and right products of degree-one displacement
   classes with a cube \(x_t^3\).
2. The degree-four classes of sums of \(n_t\) whose
   degree-three cube classes sum to zero.

To see completeness, expand each left and right
multiplier of \(n_t\) into its augmentation scalar
and its degree-one part. The terms omitted have
degree at least five. The degree-three part can
only come from scalar multipliers, and it has to
cancel. In particular a calculation using just
the ideal generated by the leading homogeneous
cubes can miss the second type. The degree-four
piece of the group kernel can only come from the
primitive part of this resulting subspace.

### A cubic quotient can erase the second derived subgroup in degree four

In \(\mathrm{UT}_5(\mathbb F_2)\) impose the relation
\(a+b+c=0\) on the first three of the four first
superdiagonal entries \(a,b,c,d\). This defines a group
\(G\) of order \(512\). For any displacement \(D\) the
only possible entry of \(D^4\) is \(abcd\) at position
\(15\). It vanishes under the relation, so \(G\) has
exponent dividing four.

Binary elimination for \(T=G\) gives the universal cubic
ideal rank \(492\) and group kernel precisely
\(\{1,z\}\), where \(z=I+E_{15}\). The computation can be
reproduced by ordering the ten upper entries row by row
and retaining the bit patterns with even parity in
positions \(12,23,34\). Index the retained matrices by
their resulting order. For each matrix \(g\) with
\(g^2\ne1\), partition the retained matrices into orbits
under right multiplication by \(g\). Reduce the
four-point bitset of each orbit against a binary row
basis, adding its remainder under the highest occupied
bit if nonzero. Finally reduce each bitset
\(\{1,h\}\) for \(h\ne1\) against the basis. The only
zero remainder is for \(z\).

This loss occurs in precisely degree four. It lies at
least that deep by the general cubic kernel bound.
The natural matrix representation sends the
augmentation ideal to strictly upper triangular
matrices, so it kills \(J^5\) and sends \(1+z\) to
\(E_{15}\ne0\).

In fact \(G''=\langle z\rangle\). All commutators
lie on or above the second superdiagonal, and their
commutators can have only the \(15\) entry. To attain it,
choose elements with first superdiagonals \(1100,0110,0001\).
The commutator of the first two has second superdiagonal
\((1,1,0)\), and that of the last two has second
superdiagonal \((0,0,1)\). Their commutator has \(15\)
entry one. Hence the group has derived length three
and its universal cubic quotient has derived length two.

### Cubic displacement does not imply metabelianity

Let \(B\) be the free nonunital associative algebra
over \(\mathbb F_2\) on four letters, truncated by
setting all words of length five or more to zero.
Let \(I\) be the two-sided ideal generated by \(v^3\)
for **all** \(v\in B\), and set \(A=B/I\).
Every element of \(A\) has cube zero. Nevertheless
the group \(1+A\) has derived length three.

For a certificate, write a word by listing its four
letter indices. Define a binary linear functional
on \(B\) that takes the value one on these six words
and zero on every other word:
\[
  1234,\quad 1432,\quad 3214,\quad 3421,\quad 4231,\quad 4312.
\]
It annihilates \(I\). To check this, write \(v=l+q+\cdots\)
with \(l\) linear and \(q\) quadratic. Only
\(l^2q+lql+ql^2\) can contribute to the functional on
\(v^3\). For any ordered pair of distinct letters
forming a monomial of \(q\), its coefficient in this
evaluation is the parity of that pair's occurrences
as adjacent letters in the six words, multiplied by
the coefficients of the two remaining letters in \(l\).
Every ordered pair in the list occurs exactly twice,
or zero times. Monomials with repeated letters do not
contribute. Thus the functional vanishes on \(v^3\).

For products of \(v^3\) with a letter on either side,
only \(l^3\) can matter. Every letter occurs an even
number of times as a first letter, and an even number
of times as a last letter, in the six words. For a
fixed multiplier letter the other three coefficients
of \(l\) occur as the same product in every contributing
word, so these evaluations are zero as well. Any
product with at least two extra letters vanishes by
truncation. This proves that the functional
annihilates the entire ideal.

Now take the double commutator
\[
  [[1+x_1,1+x_2],[1+x_3,1+x_4]]
\]
in \(1+B\). Its displacement has degree four and equals
\((x_1x_2+x_2x_1)(x_3x_4+x_4x_3)\) plus the reversed
product. Exactly three of the six listed words occur,
namely \(1234,3421,4312\). The displacement therefore
survives in \(A\). The filtration by word length gives
\((1+A)''\subseteq 1+A^4\), which is central and abelian
since \(A^5=0\). Hence the derived length is exactly
three.

The action of \(1+A\) by left multiplication on the
unitization of \(A\) is faithful. Its displacement
operator for \(1+v\) is left multiplication by \(v\),
so its cube is zero. This supplies an exact one-shift
example that retains a nontrivial second derived
subgroup. The loss of that subgroup in the constrained
unitriangular example is therefore not a universal
consequence of cubic displacement.

### The adjoint group of a cube-zero algebra has derived length at most three

Let \(A\) be an associative algebra of characteristic two such
that every element has cube zero. Let \(C\) be the two-sided
ideal generated by the additive commutators. Then \(C^3=0\),
so \(1+A\) has derived length at most three. The example above
attains the bound.

Lopatin's multilinear basis theorem gives dimension \(n(n-1)\)
for the degree-\((1,\ldots,1)\) component of the free cube-zero
algebra on \(n\ge4\) letters over an infinite field of
characteristic two. The constant functional on words and the
functionals indicating the presence of each ordered adjacent
pair of letters annihilate its relations. They span the dual
of that component. To verify the span, suppose a linear
combination of these functionals vanishes on every permutation
word and let \(a_{uv}\) be the ordered-pair coefficients.
Swapping two letters \(u,v\) in the first two positions,
with a third letter \(w\) next, gives
\(a_{uw}+a_{vw}=a_{uv}+a_{vu}\). Swapping the final
two positions with predecessor \(w\) likewise gives
\(a_{wu}+a_{wv}=a_{uv}+a_{vu}\). Adding shows the
symmetric sums \(a_{uv}+a_{vu}\) all have one common
value. With \(w\) fixed, summing the first equality
over pairs of three other letters shows the common
value is zero. Then the off-diagonal entries in each
column are constant. Symmetry makes all off-diagonal
entries equal. The only dependence is thus the sum of
all adjacency indicators equaling \(n-1\) times the
constant functional. There are \(n(n-1)\) independent
functionals as claimed.
[Lopatin, Lemma 5 and Theorem 1](https://arxiv.org/abs/math/0606519)

Consider a product of three simple additive commutators,
with arbitrary words before, between and after them, using
distinct free letters throughout. Each commutator gives
two orders for its pair. The constant functional vanishes
on this sum by parity. For an ordered adjacency indicator,
at most two of the three commutator pairs contain either
letter tested by the indicator. Swapping the two letters
of an untouched commutator pair preserves the adjacency
test and pairs the summands, so the indicator vanishes.
The dual span therefore shows that the product is an
identity over an infinite field of characteristic two.

The multilinear consequence also holds over \(\mathbb F_2\).
Indeed the multilinear relation space of Lopatin's free
algebra is spanned by the six-term full linearizations of
the cube identity on disjoint words, multiplied on either
side by words. The cube and its partial linearization
have repeated letters and do not enter this component.
Those full linearizations follow by inclusion-exclusion
from cubes even over \(\mathbb F_2\). The rank and
membership calculation descends to \(\mathbb F_2\) since
all relation coefficients lie there. Allowing repeated
letters by substitution proves \(C^3=0\) in every \(A\)
as stated.

The quotient of \(1+A\) by \(1+C\) is abelian, and
\([1+C,1+C]\le 1+C^2\), which is abelian as
\(C^3=0\). This proves the group bound. The argument
applies to a whole cube-zero algebra. A cubic group
representation only imposes the cube identity on
the displacements of its group elements, so a separate
argument would be needed to obtain the same bound there.

### The displacement span need not be cube-zero

Let \(G=\mathrm{UT}_4(\mathbb F_2)\) on its faithful
universal cubic module, and write \(g_{ij}=I+E_{ij}\).
In its displacement algebra the element
\[
  u=(g_{12}-1)+(g_{23}-1)+(g_{34}-1)
\]
has nonzero cube. For a finite certificate, number matrices
by the bit patterns of their six upper entries in row
order, starting at bit zero. The representatives of \(u\)
in the group basis have indices \(0,1,8,32\). Its cube has
support
\[
  1,3,9,10,11,24,32,40,41,48,56,63.
\]
Use the functional of parity on the indices
\[
  4,5,6,7,18,19,20,21,26,27,30,31,
  36,37,38,39,50,51,52,53,58,59,62,63.
\]
Each left coset of an order-four cyclic subgroup meets
this set in even size, as checked by enumerating the
\(64^2\) indexed pairs \((a,g)\) with \(g^2\ne1\) and testing
the four positions \(a,ag,ag^2,ag^3\). The listed cube
support meets it in odd size. Thus the functional
annihilates the universal cubic ideal and detects \(u^3\).

There is nonetheless a degree-one consequence. In the
image of the augmentation filtration, every first graded
class is represented by some \(g-1\). This follows because
\(g\mapsto g-1\bmod J^2\) is additive on products and the
individual displacements span over \(\mathbb F_2\).
Consequently every degree-one class cubes to zero in
degree three. The example shows that the corresponding
cube can have a nonzero higher-degree part. In particular
one cannot apply the adjoint-group bound by simply
asserting the cube identity on the displacement span.

### Cubic displacement polarizes across different filtration degrees

Let \(G\) be a cubic group in characteristic two, meaning
\((g-1)^3=0\) in its representation for every \(g\in G\).
Filter its displacement algebra by the images of the
powers of the augmentation ideal. Suppose \(X,Y,Z\)
are graded classes represented by individual group
displacements \(g-1,h-1,k-1\) of positive filtration
degrees \(a,b,c\). Then
\[
  XYZ+XZY+YXZ+YZX+ZXY+ZYX=0
\]
in degree \(a+b+c\), without an equality assumption on
the degrees.

For the proof, take the sum of the cubes of the
displacements of all eight ordered subproducts of
\(ghk\), including the empty product. Every cube is
zero. Write \(g=1+x,h=1+y,k=1+z\) and expand before
summing. A monomial missing one of \(x,y,z\)
cancels by pairing the two choices for the missing
factor. In the remaining terms, the part of lowest
possible weighted degree \(a+b+c\) uses each symbol
exactly once. Each of the three displacement factors
in the cube must supply at least one symbol. Hence
this part comes just from the six orders of the
three linear terms. All remaining monomials have
larger weighted degree.

A two-variable variant gives
\[
  X^2Y+XYX+YX^2=0
  \qquad\text{in degree }2a+b\text{ if }a<b.
\]
Use the cubes of \(gh,g,h,1\) after taking their
displacements. Surviving monomials use both symbols.
The lowest possible weight is \(2a+b\), and the
three orders with two copies of \(x\) give its entire
contribution. When \(a=b\), the same argument gives
the sum of this expression and the one with \(X,Y\)
interchanged, as expected from polarizing cubes over
\(\mathbb F_2\).

These identities hold on the graded classes coming
from the group, including classes represented by
deep commutators and powers. They do not yet give
the corresponding identities on arbitrary products
in the graded associative algebra.

### Homogeneous adjoints in the graded displacement Lie algebra are 3-Engel

Write \(F_i\) for the image of the \(i\)-th augmentation
power in the displacement algebra and
\(G_i=\{g:g-1\in F_i\}\). The images of \(G_i\) under
\(g\mapsto g-1\bmod F_{i+1}\) form vector spaces over
\(\mathbb F_2\): products add the classes. These spaces
are closed in the associated graded algebra under Lie
brackets and restricted squares, by the leading terms
of group commutators and squares.

For homogeneous group-induced classes \(X,Y\), the class
\(X^2\) is represented by the displacement of \(g^2\) if
\(X\) is represented by that of \(g\). Apply full cubic
polarization to \(X,X^2,Y\). The terms \(X^3Y\) and
\(YX^3\) each occur twice and cancel. The result is
\[
  XYX^2+X^2YX=0.
\]
Also \(X^3=0\) by the original cubic displacement law.
It follows that
\[
  [Y,X,X,X]
  =YX^3+XYX^2+X^2YX+X^3Y=0
\]
for the left-normed Lie bracket. Thus the adjoint
operator of a homogeneous group-induced class has
cube zero on the whole graded Lie algebra of
group-induced classes, by linearity in \(Y\).

In group filtration terms, this gives the extra step
\[
  [h,g,g,g]\in G_{b+3a+1}
  \qquad (g\in G_a,\ h\in G_b).
\]
The usual filtration estimate only puts this
commutator in \(G_{b+3a}\). The proof concerns
homogeneous adjoints and one step of filtration
gain. A uniform derived-length conclusion would
require control of mixed adjoints or an argument
that iterates the gain on suitable group words.

### Mixed adjoints are 3-Engel on the sufficiently deep graded tail

Let \(L\) be the graded Lie algebra of group-induced
classes in the preceding argument. For \(X,Y\in L\)
put \(P(X,Y)=X^2Y+XYX+YX^2\) in the associated
associative algebra. The full cubic polarization
vanishes on all triples of elements of \(L\), by
trilinearity and the homogeneous identity. The
commutator derivation gives
\[
  [P(X,Y),Z]
   =T_3(X,[X,Z],Y)+P(X,[Y,Z])
   =P(X,[Y,Z])
   \qquad(Z\in L).
\]
Here \(T_3\) denotes the sum of all six triple products.
The first term comes from differentiating the two
occurrences of \(X\) and vanishes because
\([X,Z]\in L\).

Write \(X=\sum_i X_i\) by homogeneous degree and let
\(D\) and \(d\) be the greatest and least degrees
present. Its cube expands as
\[
  X^3=\sum_{i,j,\ i\ne j}P(X_i,X_j),
\]
since all homogeneous cubes and all full
polarizations of three different components are zero.
For homogeneous \(Z\) of degree \(e>D-d\), the
preceding derivation formula makes
\([P(X_i,X_j),Z]\) equal to \(P(X_i,[X_j,Z])\).
The second argument has degree \(j+e>i\).
The unequal-degree partial polarization proved above
therefore makes this term zero.

The restricted square \(X^2\) belongs to \(L\), since
it is the sum of the homogeneous squares and the
pairwise Lie brackets. Full polarization on
\(X,X^2,Z\) gives \(XZX^2+X^2ZX=0\), so
\([Z,X,X,X]=[Z,X^3]\). Thus \((\operatorname{ad}X)^3\)
vanishes on the sum of homogeneous components of
degree \(>D-d\), even if \(X\) is inhomogeneous.
In particular the mixed obstruction has bounded
support in the input degree in terms of the spread
of degrees of \(X\). This estimate does not give a
uniform spread bound for arbitrary derived words.

### The mixed cube obstruction vanishes on the ideal generated by its repeated class

Keep \(L\) and \(P(X,Y)=X^2Y+XYX+YX^2\) as above.
Fix a homogeneous group-induced class \(X\), and let
\(L_X\) be the Lie ideal generated by \(X\). Then
\[
  P(X,L_X)=0,\qquad [P(X,L),L_X]=0.
\]
Indeed, \(P(X,-)\) is linear, and the derivation identity
above shows that its kernel is a Lie ideal of \(L\).
Since \(P(X,X)=X^3=0\), that kernel contains \(L_X\).
For \(Z\in L_X\), the bracket \([Y,Z]\) belongs to \(L_X\)
for every \(Y\in L\), so
\([P(X,Y),Z]=P(X,[Y,Z])=0\).

For an inhomogeneous \(U=\sum_i X_i\), with nonzero
homogeneous components \(X_i\), it follows that its cube
centralizes \(\bigcap_i L_{X_i}\), since each mixed summand
\(P(X_i,X_j)\) centralizes \(L_{X_i}\). As in the preceding
argument, \([Z,U,U,U]=[Z,U^3]\), so the mixed Engel law
holds on that intersection regardless of input degree.
Also the cube itself is zero whenever, for every pair
\(i>j\), the lower-degree component \(X_j\) belongs to
\(L_{X_i}\). In this case the displayed ideal criterion
kills \(P(X_i,X_j)\), and unequal-degree polarization
kills the opposite ordered term.

These statements give an alternative to the degree
threshold when the inputs are related through a Lie
ideal. The identities obtained so far do not place
the components of an arbitrary balanced derived word
in the required ideals.

### A square on a centralizer fixes the image of the central element's square

There is an exact consequence of cubic displacement for
commuting elements, with no passage to the graded algebra.
If \(g,h\) commute, write \(x=g-1\), \(y=h-1\).
Then \(x,y\) commute and \(x^3=y^3=0\). The cube of
the displacement of \(gh\) gives
\[
  0=(x+y+xy)^3=x^2y+xy^2.
\]
Multiplying by \(x\) gives \(x^2y^2=0\). Thus every
square from \(C_G(g)\) fixes \(\operatorname{im}(g^2-1)\)
pointwise. This image is invariant under the centralizer,
so the centralizer action there factors through its
quotient by its subgroup generated by squares. In
particular, that action is elementary abelian.

If \(B\lhd G\) is abelian, there is a corresponding
square-zero ideal in the full displacement algebra.
Let \(I\) be the two-sided ideal in the image of the
group algebra generated by \(b^2-1\) for \(b\in B\).
To multiply two generators with intervening group
elements, move those elements through the generators
by conjugation. Normality keeps the conjugates in
\(B\), and the two square displacements multiply
to zero by the commuting calculation. Linearity
therefore gives \(I^2=0\). The group kernel on the
algebra quotient by \(I\) is elementary abelian,
as its displacements lie in \(I\), and contains the
subgroup generated by the squares of \(B\).

This gives an exact reduction across abelian normal
subgroups of the acting group. The open case for
using it on the whole group is to find normal pieces
of this form that contain enough of the square
variation in a bounded number of steps.

### The commuting-square calculation needs commuting roots

In the faithful universal cubic action of
\(\mathrm{UT}_4(\mathbb F_2)\), take
\[
  g=I+E_{12}+E_{23},\qquad h=I+E_{23}+E_{34}.
\]
Their squares \(I+E_{13}\) and \(I+E_{24}\) commute.
But the product of their square displacements is nonzero
on the universal module. In the row-order indexing
above it has support \(\{0,2,16,18\}\). The same
24-index parity functional used for the displacement-span
example meets this support only at \(18\). It therefore
detects the product while annihilating the cubic ideal.
Thus an abelian subgroup generated by squares does
not by itself give a square-zero ideal of their
displacements.

One extension uses the roots before taking squares.
If \(B_1,\ldots,B_k\) are abelian normal subgroups
of an exact cubic group, let \(I_i\) be the ideal
generated by their individual square displacements.
Each \(I_i^2=0\). The sum \(I=\sum_i I_i\) satisfies
\(I^{k+1}=0\): every product of \(k+1\) factors
from the individual ideals has a repeated index,
and all intervening factors can be absorbed into the
first occurrence by its two-sided ideal property.

If the subgroup of \(G\) generated by all squares
is generated by the \(B_i^2\), the action quotient
by \(I\) has exponent at most two and is abelian.
The group kernel lies in \(1+I\), whose derived
series satisfies \((1+I)^{(j)}\le 1+I^{2^j}\).
In this case the original faithful cubic group has
derived length at most \(1+\lceil\log_2(k+1)\rceil\).
The hypothesis is a covering condition on the
roots, so it avoids assuming the false annihilation
statement for arbitrary commuting squares.

### The number of abelian subgroups needed for square roots is unbounded

Use the class-two group from the quadratic square-span
example above. Its quotient by the center is
\(V=\mathbb F_2^n\), and its elementary abelian center
\(W\) has independent basis elements \(z_i,z_{ij}\)
for \(1\le i\le n\) and \(1\le i<j\le n\).
The commutator pairing is the inclusion of
\(\Lambda^2V\) with basis image \(z_{ij}\), and the
quadratic square map satisfies \(q(e_i)=z_i\).

An abelian subgroup has image of dimension at most one
in \(V\). If its image contained independent \(u,v\),
their wedge would be nonzero, and hence so would their
commutator. Since the center is elementary abelian,
the squares from an abelian subgroup generate a group
of order at most two: the only possible nontrivial
square is \(q(u)\) for its one nonzero image \(u\).

The subgroup generated by all squares equals \(W\).
Indeed the squares above \(e_i\) give the \(z_i\),
and those above \(e_i+e_j\), together with the
previous squares, give the \(z_{ij}\) by polarization.
Thus to generate the full square subgroup using squares
from abelian subgroups requires at least
\(n+\binom{n}{2}\) subgroups. This bound is attained by
taking the preimages of the lines through \(e_i\) and
\(e_i+e_j\). Each preimage is abelian and normal.

The group has exponent at most four and class two,
so the earlier dimension-subgroup argument gives a
faithful universal cubic action. Hence exact cubic
displacement cannot provide a uniform bound on the
number of abelian normal subgroups needed in the
root criterion. In this example the whole square
subgroup is central, and the original group has
derived length two for \(n\ge2\).

### A single square displacement satisfies an exact sandwich identity

Let \(x=g-1\) and \(u=x^2=g^2-1\) for a cubic action,
and let \(h\) be any group element. Then
\[
  u h u h u=0.
\]
To see this, the four powers of \(g\) are
\(1,1+x,1+u,1+x+u\), using \(x^3=0\).
For \(t=g^i h\), the norm \(1+t+t^2+t^3\)
vanishes. Sum these equations over the four powers
and write \(t=A+\epsilon B+\eta C\) with
\(A=h,\ B=xh,\ C=uh\). The sum retains precisely
the terms containing both \(B\) and \(C\).
Multiplying on the left by \(u\) kills every term
starting with \(B\) or \(C\), because \(ux=u^2=0\).
Only the two cubic terms starting with \(A\)
remain, giving
\[
  u h x h u h+u h u h x h=0.
\]
On right multiplication by \(h^{-1}x\), the first
term vanishes and the second becomes \(u h u h u\).

For any \(h\), the norm identity also gives
\(h^{-1}=1+h+h^2\), and applying the sandwich identity
to \(h^{-1}\), \(h\), and \(h^2\) gives
\[
  u h u h^{-1}u=u h^2 u h u.
\]
Here the cross terms in the expansion for \(h^{-1}\)
are equal, since both pure squares of the sandwich
vanish. This reduces the first repeated alternating
product of the displacements of \(g^2\) and its
\(h\)-conjugate to an expression involving \(h^2\).
It does not establish that the normal closure of a
square is abelian.

### A rank-one square has elementary abelian normal closure

Let \(u=g^2-1\) have rank one in a faithful cubic action
and put \(W=\operatorname{im}u\). For any \(h\) in the group,
the endomorphism \(u h|_W\) has square zero by the sandwich
identity \(u h u h u=0\) and surjectivity of \(u\) onto \(W\).
On a one-dimensional space this implies \(u h|_W=0\).
Equivalently \(u h u=0\) for every \(h\).

It follows that any product of two conjugates of \(u\)
vanishes: after removing the outer conjugating factors,
the product is one of the sandwiches \(u h u\). The
span of these conjugates is a square-zero algebra, and
its additive group is identified with a subgroup of
the acting linear group by \(v\mapsto 1+v\).
Consequently the normal closure of \(g^2=1+u\) is
elementary abelian. More explicitly, on the span of
the translates of \(W\), all these displacements
vanish, and they take the whole space into that span.

When \(\operatorname{rank}u>1\), the same compression
\(u h|_W\) still has square zero and hence rank at most
\(\lfloor \dim W/2\rfloor\). In particular
\(\operatorname{rank}(u h u)\le
\lfloor \operatorname{rank}(u)/2\rfloor\) for every \(h\).
This gives a rank decrease for pairwise products
of conjugate square displacements, but a further
argument would be needed to iterate it through
arbitrary products.

### Rank-two square displacements generate a cube-zero ideal

Retain \(u=g^2-1\), put \(W=\operatorname{im}u\), and
write \(A_h=u h|_W\). The sandwich law says \(A_h^2=0\)
for every \(h\). For any pair \(h,k\), the action of
the group element \(h g^2 k\) gives the compression
\[
  A_{h g^2 k}=A_{hk}+A_hA_k.
\]
Both \(A_{h g^2 k}\) and \(A_{hk}\) are square-zero.
On expanding the square it follows that
\[
  (A_hA_k)^2=[A_{hk},A_hA_k].
\]
The right hand side has trace zero. In characteristic
two, \(\operatorname{tr}(M^2)=\operatorname{tr}(M)^2\),
so \(\operatorname{tr}(A_hA_k)=0\) for every pair.

If \(\dim W=2\), each nonzero \(A_h\) has rank one,
with image and kernel equal to the same line. Two
such operators with distinct lines have nonzero
trace product: take their respective image lines
as the two coordinate axes, in which basis the
operators are nonzero opposing elementary matrices.
Thus all nonzero \(A_h\) have a common line, and
\(A_hA_k=0\) for every pair. In particular
\(u h u k u=A_hA_k u=0\).

The two-sided ideal generated by \(u\) in the image
of the group algebra therefore has cube zero. The
group normal closure of \(g^2=1+u\) lies in its
adjoint group and has nilpotency class at most two,
since commutators lie in one plus the square of
the ideal and that subgroup is central. This
extends the rank-one result, with a bound independent
of both the group order and the full module dimension.
The trace identity is available in all ranks, even
though the common-line argument is specific to rank two.

### Products of square compressions have trace zero

In fact every nonempty product of compressions \(A_h=u h|_W\)
has trace zero, in every rank. For \(h_1,\ldots,h_m\), expand
\[
  A_{h_1}\cdots A_{h_m}
     =u h_1(g^2-1)h_2\cdots(g^2-1)h_m|_W.
\]
It is a sum of compressions of group elements, obtained by
choosing either \(g^2\) or \(1\) in each parenthesis. Each
summand has square zero, and hence trace zero.

This suffices for rank three as well. If \(\dim W\le3\),
each nonzero compression has rank one, so write it as
\(v_i f_i\) with image vector \(v_i\) and linear functional
\(f_i\). Put a directed edge \(i\to j\) if \(f_i(v_j)\ne0\).
A directed cycle would give a product with nonzero trace:
its trace is the product of those edge values around the
cycle. Thus the finite graph is acyclic.

A nonzero product of \(m\) compressions gives a directed
path, which we can index by \(1,\ldots,m\) along the path.
All \(f_i(v_j)\) with \(j\le i\) vanish, since a backward
edge would close a cycle. The values \(f_i(v_{i+1})\)
are nonzero for \(i<m\), so the array with rows
\(f_1,\ldots,f_{m-1}\) and columns \(v_2,\ldots,v_m\)
is triangular and invertible. Therefore those vectors
are independent, and \(v_1\) is independent of them
because it is nonzero and killed by each of those rows.
The nonzero functional \(f_m\) kills all \(m\) vectors,
so \(m\le\dim W-1\). This proves that products of
\(\dim W\) compressions vanish. Consequently the ideal
generated by \(u\) has \((\dim W+1)\)-st power zero.
The normal closure of a rank-three square has class
at most three and derived length at most two.

### The invariant flag gives a normal-closure bound in every rank

There is a direct strengthening of the compression argument.
Let \(G\) be any finite 2-group acting faithfully in
characteristic two, and fix \(u=g-1\) for any \(g\in G\).
Put \(W=\operatorname{im}u\) and \(r=\dim W\).
The normal closure of \(g\) has nilpotency class at most
\(r\). In fact the two-sided ideal generated by \(u\)
in the image of the group algebra has \((r+1)\)-st
power zero.

Take a complete \(G\)-invariant flag \((V_i)\) of the
module. Each \(h\) preserves the flag and \(u\) lowers it
by one step, since each one-dimensional quotient has
trivial action. The flag \(W\cap V_i\) on \(W\), after
deleting repetitions, has length \(r\). At the index of
each dimension jump, the compression \(u h|_W\) maps
the corresponding member into the previous distinct
member. Indeed its image is contained in
\(W\cap V_{i-1}\), which is precisely that previous
member. Hence any product of \(r\) compressions vanishes.

After expanding the factors of the ideal in the group
basis, its \((r+1)\)-st power is spanned by expressions
\[
  h_0u h_1u\cdots h_ru h_{r+1}.
\]
Between the outer group elements these apply \(r\)
compressions to the image of the rightmost \(u\).
They are therefore zero. Commutators in \(1+I\) for
this ideal \(I\) raise the ideal-power filtration,
which bounds its nilpotency class by \(r\). The normal
closure lies in \(1+I\).

For an exact cubic group this applies to all of its
squares because a faithful cubic group has exponent
dividing four and hence is a 2-group when finite.
It gives the earlier class bounds in ranks one through
three and extends them to higher ranks. The remaining
difficulty is to bound the subgroup generated by
different square normal closures without a rank or
generator count bound.

### Common image heights control simultaneous normal closures

Let \(K\) be a finite 2-group acting faithfully in
characteristic two, with a complete invariant flag
\(0=V_0<V_1<\cdots<V_n=V\). For any set of group
elements \(S\), consider the union \(P\) of the
indices where one of the flags
\[
  \operatorname{im}(s-I)\cap V_i,\qquad s\in S,
\]
jumps in dimension. The normal subgroup generated
by \(S\) has class at most \(|P|\), independently
of how many elements occur in \(S\).

Indeed every nonzero vector in an individual
displacement image has height in \(P\), where
height means the first index containing the vector.
Every displacement strictly lowers height, while
group elements preserve it. Hence a nonzero product
of displacements \(s-I\), with arbitrary intervening
group elements, exhibits a strictly decreasing
sequence in \(P\), one height after each displacement.
Such a product cannot have more than \(|P|\)
displacement factors. Expansion in the group basis
now shows that the two-sided ideal generated by those
displacements has \((|P|+1)\)-st power zero, giving
the asserted bound for the normal subgroup inside its
adjoint group. Overlap of the individual jump sets
is allowed even if the span of the images has
many more jumps.

For the shifted-square problem, let a density
\(\delta\) subset \(T\) of a coset of a normal
2-subgroup \(H\) consist of elements of order dividing
four. Fix \(a\in T\), use \(K=\langle H,a\rangle\),
and take \(S=\{t^2a^{-2}:t\in T\}\subseteq H\).
If these displacements have a bounded union of
image heights, factor out their normal closure in \(K\).
The selected squares agree in that quotient, so
multiplication by \(a^{-1}\) gives an inversion
proportion at least \(\delta\) in the image of \(H\).
The quotient fibres in the original coset have equal
size. Bors then bounds its derived length, and the
ideal estimate bounds the kernel. This gives
descent under a shared flag condition on square
differences, rather than a bound on the number of
square values. Whether the exact cover can enforce
such a flag condition remains open.

### Paths in an invariant flag refine the image-height bound

The dispersed-square \(\mathrm{UT}_3(\mathbb F_{2^n})\)
example rules out a uniformly bounded set of image
heights for a fixed positive-density subset. For
large \(n\), any such subset has at least two square
values. Their difference has rank \(n\), so in
every complete flag its image has exactly \(n\)
dimension jumps. In fact all nonzero square
differences in this example have the same image
\(\mathbb F_{2^n}e_1\).

The height bound can be refined to account for
products of displacements. Given a complete
invariant flag and a set of group elements \(S\),
draw an edge \(i\to j\) if some \(s-I\), \(s\in S\),
takes a vector of height \(i\) to a nonzero vector
of height \(j\). Every edge points to a lower
height. If the longest directed path has length
\(b\), a nonzero product of displacements with
intervening group elements has at most \(b\)
displacement factors. Group elements preserve
height and the application of each factor
contributes one edge. Thus again the ideal
generated by the displacements has \((b+1)\)-st
power zero. This condition can replace the
image-height count in the shifted-square descent.

For the dispersed-square example the longest path
can be made of length one. Start the flag with
the common image of the square differences, which
is fixed pointwise by the unitriangular group.
All the square differences kill this image, so
each edge goes from above it into it, and two
edges cannot concatenate. This explains how the
flag proof can handle large-rank differences in
that example. A general bound would need to
control chains of transitions in the square
differences, since the total number of their
image heights is unbounded.

Conversely, if the ideal \(I\) generated by the
displacements satisfies \(I^{b+1}=0\), refine the
invariant chain \(V\supseteq IV\supseteq\cdots
\supseteq I^{b+1}V=0\) to a complete invariant flag.
Every edge goes strictly down a layer of this chain,
since each displacement maps \(I^jV\) into \(I^{j+1}V\).
The resulting graph has path length at most \(b\).
Thus the best such flag bound exactly measures the
length of nonzero products in the ideal, in a faithful
matrix algebra.

### Centrality of one square in the other root's centralizer suffices

In an exact cubic group, suppose \(s=g^2\) commutes
with \(h\). Since \(s^2=1\), we have \((sh)^2=h^2\).
The quartic norms of \(h\) and \(sh\) both vanish,
so
\[
  (1+h)(1+h^2)=0,\qquad
  (1+sh)(1+h^2)=0.
\]
Adding and multiplying by \(h^{-1}\) gives
\[
  (1+s)(1+h^2)=0.
\]
This needs only commutation of \(s\) with \(h\).
It explains why the previous counterexample with
commuting squares is possible: two square values
can commute even if one of them does not commute
with the other root.

Consequently, if \(B\lhd G\) and all squares of
elements of \(B\) lie in \(Z(B)\), their
displacements generate a square-zero ideal of
the full acting algebra. For two ideal generators,
conjugate one through any intervening group
element. The new root lies in \(B\) by normality,
so the displayed product vanishes. This includes
normal class-two subgroups of exponent four,
where the commutator subgroup has exponent two
and therefore every square is central in the
subgroup. In particular it handles the almost-free
class-two example using one ideal even though
its square generators require quadratically many
abelian normal root subgroups.

### Products of squares factor through the commutator with the other root

Let \(s=g^2\) in an exact cubic group and let \(h\) be
arbitrary. The quartic norm is
\((1+t)(1+t^2)\). Subtracting the norms of \(sh\)
and \(h\) in characteristic two gives
\[
  (1+s)h(1+h^2)+(1+sh)((sh)^2+h^2)=0.
\]
Using \(s^2=1\) and cancelling \(h\) on the right,
we obtain the exact factorization
\[
  (s-1)(h^2-1)=(1+sh)(shs+h).
\]
Since \(shs+h\) is the displacement of the commutator
\([s,h]\) up to invertible factors, it follows that
\[
  \operatorname{rank}\big((g^2-1)(h^2-1)\big)
      \le \operatorname{rank}([g^2,h]-1).
\]
This recovers square-product annihilation when one
square commutes with the other root and quantifies the
noncentral case.

More generally, for a normal subgroup \(B\lhd G\),
let \(I\) be the two-sided ideal of the acting algebra
generated by \(b^2-1\) for \(b\in B\). Let \(J\) be the
ideal generated by the displacements of the group
\([B^2,B]\), where \(B^2\) denotes the subgroup generated
by squares. Then \(I^2\subseteq J\subseteq I\).
For the first inclusion, move any intervening group
element through the second square displacement by
conjugation and apply the factorization to the two
resulting roots in \(B\). For the second, every element
of \(B^2\) maps to the identity modulo \(I\), so its
commutators do as well. If \(J^k=0\), then \(I^{2k}=0\).
Thus the nilpotence problem for the square ideal can
be reduced to the ideal from commutators of squares
with roots. The latter is trivial in the earlier
central-square case, but its power needed in the
general case remains unknown.

### Central square commutators give a cube-zero square ideal

The square-product argument also works with any centralizing
involution \(s\), regardless of whether \(s\) itself is a square.
If \(s^2=1\) and \([s,h]=1\), subtracting the norms of \(sh\)
and \(h\) gives \((s-1)(h^2-1)=0\). The reverse product
also vanishes since these two factors commute.

Let \(B\lhd G\) be a normal subgroup of an exact cubic group
and suppose \(D=[B^2,B]\le Z(B)\).
This subgroup is elementary abelian. To see it, \(D\) is
generated by the commutators \([s,h]\) for squares \(s\) and
roots \(h\) in \(B\), because the commutators are central
and squares generate \(B^2\). For each such \(s\), centrality
gives \([s,h]^2=[s^2,h]=1\). This proves the claim about \(D\).

With \(I,J\) the square and square-commutator ideals above,
we now have \(IJ=JI=0\). Indeed conjugation by an intervening
group element preserves \(B\) and \(D\); its resulting central
involution from \(D\) annihilates the other square displacement
by the preceding calculation. Since \(I^2\subseteq J\), it follows
that \(I^3=0\).

In particular, this applies to every normal subgroup \(B\) of
nilpotency class at most three. In \(B/\gamma_3(B)\), exponent
four and class at most two make the squares central, hence
\(D\le\gamma_3(B)\le Z(B)\). The conclusion bounds the square
ideal in the entire ambient acting algebra even when \(B\)
has large order or is far from abelian.

### Powers of the square ideal follow a relative central series

For a normal subgroup \(B\) of an exact cubic group, define
\(D_0=B^2\) and \(D_{i+1}=[D_i,B]\). Let \(J_i\)
be the two-sided ideal generated by the displacements
of \(D_i\) in the ambient acting algebra, so \(J_0=I\)
is the square ideal. Then
\[
  I J_i\subseteq J_{i+1},\qquad
  J_i I\subseteq J_{i+1},\qquad
  I^{i+1}\subseteq J_i.
\]

First, every \(D_i/D_{i+1}\) is elementary abelian.
For \(i=0\) the quotient is abelian and is generated
by squares, which are involutions. For the induction,
work modulo \(D_{i+2}\), where the commutators
\([d,b]\), \(d\in D_i,\ b\in B\), are central in \(B\).
Then
\([d,b]^2=[d^2,b]=1\), since \(d^2\in D_{i+1}\).
These commutators generate \(D_{i+1}/D_{i+2}\),
which is already abelian by definition.

Now work in the acting algebra modulo \(J_{i+1}\).
The images of \(D_i\) are involutions centralizing
the image of \(B\). The cubic norm identities pass
to this quotient. Subtracting the norms of \(h\) and
\(s h\), for \(h\in B,\ s\in D_i\), therefore kills
the product of the square displacement of \(h\) and
the displacement of \(s\) in either order. To insert
an intervening group element in a product of the
two ideals, conjugate it through a displacement.
Both \(B\) and \(D_i\) are normal in the ambient group,
so this leaves the same types of factors. This proves
the first two inclusions, and the third follows by
induction on \(i\).

Thus if \(D_d=1\), then \(I^{d+1}=0\). For example,
if \(B\) has class \(c\ge2\), we have
\(D_1\le\gamma_3(B)\) because squares are central in
\(B/\gamma_3(B)\). Induction gives
\(D_i\le\gamma_{i+2}(B)\) for \(i\ge1\). In particular
\(I^c=0\), recovering the class-three result and
extending it to every fixed class. The ambient ideal
bound depends on the relative central depth of the
square subgroup, which can still be unbounded in
exact cubic actions.

### The square subgroup has bounded class in the metabelian case

Let \(B\) be a finite metabelian group of exponent
dividing four. Write \(N=B'\) and \(P=B^2\).
Then \(P\) has nilpotency class at most five,
independently of the nilpotency class of \(B\) itself.
If \(N\) is elementary abelian the bound is three.

Conjugation on \(N/2N\) is a cubic action over
\(\mathbb F_2\). To see this, for \(b\in B\) and
\(n\in N\), expand \((nb)^4=1=b^4\) using
abelianity of \(N\). The action of \(b\) on \(N\)
has zero quartic norm. Reduction modulo two
turns the norm into the cube of the displacement.
The image of \(B\) on \(N/2N\) is abelian because
\(N=B'\) centralizes \(N\). Thus any two square
displacements in this conjugation action have
zero product by the commuting-root identity.
The action of all of \(P\) is generated by
these squares, and its displacements are sums
of their displacements, since their products
vanish. It follows that
\[
  [N,P,P]\ \le\ 2N.
\]
Multiplication by two maps \(N/2N\) equivariantly
onto \(2N\), using the exponent-four bound.
Hence \([2N,P,P]=1\), and \([N,{}_4P]=1\).
Since \(P'\le N\), the class of \(P\) is at most
five. If \(N\) is elementary abelian, \(2N=0\)
and the same proof gives class at most three.

In an exact cubic group this applies to any
metabelian normal subgroup \(B\). Its square
subgroup \(P\) is normal and has bounded class,
so the ambient ideal generated by displacements
of squares **in \(P\)** has fifth power zero
by the relative central-series estimate.
This bounds the ideal of the second iterated
square subgroup without using a bound on the
class of \(B\). The estimate does not give a
uniform power for the full square ideal of \(B\).

### Iterated square subgroups have bounded class at bounded derived length

For a finite group \(G\) of exponent dividing four let
\(S_0(G)=G\) and \(S_{j+1}(G)=S_j(G)^2\), with powers
denoting the generated subgroup. If \(G\) has derived
length at most \(d\ge1\), then \(S_{d-1}(G)\) has
nilpotency class at most \(c_d\), where
\[
  c_1=1,\qquad c_{j+1}=c_j+2\max(2,c_j).
\]
In particular the first bounds are \(1,5,15,45\).

For the induction, take \(N=G^{(d-1)}\), which is
abelian, and put \(P=S_{d-2}(G)\). Since the square
series commutes with quotients, the image of \(P\)
in \(G/N\) has class at most \(c_{d-1}\).
The conjugation action of \(P\) on \(N/2N\) factors
through this image, since \(N\) centralizes \(N\).
As in the metabelian argument, the norm on \(N\)
vanishes by expanding \((nb)^4\) for \(b\in P\),
so the conjugation action modulo two is cubic.

In that linear action, the earlier square-ideal bound
for class at most \(c_{d-1}\) shows that the ideal
generated by squares has power \(m=\max(2,c_{d-1})\)
zero. For the abelian case the square-zero conclusion
gives the bound \(2\). Hence for \(Q=P^2\) we have
\([N,{}_m Q]\le 2N\). The equivariant surjection from
\(N/2N\) onto \(2N\) given by doubling gives
\([2N,{}_m Q]=1\), so \([N,{}_{2m}Q]=1\).
Since \(Q\) has class at most \(c_{d-1}\) modulo
\(N\), this proves class at most \(c_{d-1}+2m\)
for \(Q=S_{d-1}(G)\).

The iterated square series of such a group also
terminates at a depth bounded in terms of \(d\).
Indeed in a class-\(c\) group of exponent dividing
four, the Jennings dimension subgroup \(D_n\)
is trivial for \(n>2c\). Each further squaring
doubles the index of the dimension subgroup in
which the resulting subgroup lies. Thus at most
\(\lceil\log_2(2c_d+1)\rceil\) further squaring
steps suffice. Conversely, every quotient
\(S_i(G)/S_{i+1}(G)\) has exponent at most two and is
abelian, so termination in \(k\) steps bounds derived
length by \(k\). Thus bounded square-series depth
and bounded derived length are equivalent as uniform
properties of finite exponent-four families. A bound
on the first square ideal under the exact cubic
hypothesis would still need a separate argument.

### A full off-diagonal block cannot build cubic groups of higher derived length

Let \(G\) act on two nonzero finite-dimensional modules
\(U,W\) in characteristic two. Form the block group with
diagonal entries given by these actions and with every
off-diagonal map \(f:W\to U\) allowed over each diagonal
pair. Suppose every matrix of that block group has cubic
displacement. Then one of the two diagonal actions is
trivial, both have exponent at most two, and the block
group is metabelian.

For one fixed diagonal pair put \(X=g_U-I\) and
\(Y=g_W-I\). Cubing the block displacement gives the
condition
\[
  X^2 f+X fY+fY^2=0
  \quad\text{for every }f:W\to U.
\]
Both \(X\) and \(Y\) are nilpotent. Evaluate on a
nonzero vector in \(\ker Y\). The image of this vector
under \(f\) can be arbitrary, so \(X^2=0\).
Next use a rank-one map \(f=v\otimes\ell\) with
nonzero \(v\in\ker X\) and arbitrary \(\ell\).
This gives \(\ell Y^2=0\) for every \(\ell\), hence
\(Y^2=0\). The remaining condition \(XfY=0\)
for all \(f\) forces \(X=0\) or \(Y=0\).
Indeed if both were nonzero, a nonzero vector in
\(\operatorname{im}Y\) could be sent by \(f\) outside
\(\ker X\).

The two action kernels therefore cover \(G\).
A group is not the union of two proper subgroups:
the product of an element exclusive to each would
belong to neither. Thus one action is trivial.
On the other action every element squares to the
identity, so the diagonal image is abelian.
The off-diagonal kernel is additive abelian, giving
derived length at most two.

This rules out obtaining unbounded derived length
by iterating unrestricted affine extensions of the
exact cubic actions. A construction using a
proper invariant subspace of the off-diagonal maps
would need to satisfy the displayed quadratic
operator equation only on that subspace.

### The maximal restricted block module is explicit

Let \(U,W\) be cubic \(G\)-modules, and let \(X_g,Y_g\)
denote the two displacements of \(g\). The largest
space of allowed off-diagonal maps in a split cubic
block extension is
\[
  M=\bigcap_{g\in G}\ker
    \bigl(f\mapsto X_g^2 f+X_g fY_g+fY_g^2\bigr)
    \ \subseteq\operatorname{Hom}(W,U).
\]
It is invariant under the action
\(f\mapsto g_U f g_W^{-1}\), since conjugating a
diagonal pair permutes the equations. Every smaller
invariant subspace gives a split extension as well.
To see that the block convention causes no change,
multiplication on the right of \(f\) by \(g_W\)
commutes with the equation for that \(g\), so the
condition for the group element with off-diagonal
block \(fg_W\) is exactly the one for \(f\).

For a single \(g\), the equations split across pairs
of its Jordan blocks. On a pair of sizes \(i,j\),
identify the Hom space with
\(\mathbb F_2[x,y]/(x^i,y^j)\) so that left and right
displacements multiply by \(x\) and \(y\).
The kernel is that of multiplication by
\(x^2+xy+y^2\). For \(1\le i,j\le3\), its dimensions
are
\[
 \begin{pmatrix}
  1&2&2\\
  2&3&4\\
  2&4&6
 \end{pmatrix}.
\]
For verification, send each basis monomial \(x^a y^b\)
to the surviving terms with exponent pairs
\((a+2,b),(a+1,b+1),(a,b+2)\) inside the rectangle.
For sizes \((1,1),(1,2),(1,3),(2,2),(2,3),(3,3)\)
the resulting ranks are \(0,0,1,1,2,3\), respectively.
The full module \(M\) is the intersection of these
single-element spaces in one common basis.

The induced conjugation action on \(M\) is itself cubic.
For one \(g\), write \(L(f)=X_gf\) and \(R(f)=fY_g\).
The operators commute on the Hom space. The
displacement of conjugation is
\((L+R)(1+R)^{-1}\). If \(f\in M\), then
\((L^2+LR+R^2)f=0\). Multiply by \(L\) and use
\(L^3=0\) to give \((L^2R+LR^2)f=0\).
Together with \(R^3=0\), this gives
\((L+R)^3f=0\), proving the claim. The converse
for an invariant map space fails: for \(U=W\)
and a nontrivial size-three block, the span of
the identity map has trivial conjugation action,
but its identity map fails the block equation
because the displacement square is nonzero.

### A restricted split cubic extension can increase derived length

For the faithful 15-dimensional universal cubic module
\(U\) of \(G=\mathrm{UT}_4(\mathbb F_2)\), take \(W=U\).
The maximal allowed block module \(M\) has dimension
\(58\). The first two successive commutator spaces
\[
  M_1=[M,G],\qquad M_2=[M_1,G']
\]
have dimensions \(46\) and \(1\), respectively.
Since \(G''=1\), the split group \(M\rtimes G\) therefore
has derived length exactly three. In contrast, the
same test on the 3-dimensional natural and
6-dimensional universal modules of
\(\mathrm{UT}_3(\mathbb F_2)\) gives dimensions
\((5,3,0)\) and \((12,7,0)\), respectively.

Here is a finite witness for the increase. In the
universal module use the quotient basis indexed by
the nonpivot group coordinates in increasing order,
with pivots taken at the highest occupied bit.
Write each matrix row as a binary integer with
the first basis index in the lowest bit.
An allowed map \(f\) has rows
\[
 (18063,16906,11705,0,10972,2572,4618,6,7199,0,0,
 1706,586,799,0).
\]
Testing the quadratic block equation for all 64
diagonal actions gives zero for every element.
Let \(g\) and \(h\) have matrix indices \(1\) and
\(22\) in the earlier upper-entry indexing,
respectively. The latter is in \(G'\).
Applying \(g\)-conjugation minus the identity to
\(f\), and then \(h\)-conjugation minus the identity,
gives the nonzero map whose rows \(1,5,6,8\)
(counting from one) are \(32767\) and whose other
rows are zero. The orbit span of this single
map has dimension eleven, so it already gives a
faithful cubic group of order \(64\cdot 2^{11}=2^{17}\)
and derived length three.

The dimensions can be reproduced by forming the
\(64\) quadratic constraints on the \(225\)
matrix entries and taking their common binary
kernel. Take the linear span of all conjugation
differences of a kernel basis under \(G\), then
that of a basis of the result under the eight
elements of \(G'\). These are the two commutator
spaces because a split extension by an additive
module has derived subgroup \([M,G]\rtimes G'\).
The example proves that a restricted block
extension can increase derived length. It does
not yet give an extension from derived length
three to four.

### A smaller derived-length-three module and a second extension test

Keep the witness \(f\) above and restrict the diagonal
group to \(K\) generated by the matrices of indices
\(1\) and \(40\). Enumeration gives \(|K|=32\) and
the span \(T\) of the \(K\)-conjugates of \(f\) has
dimension eight. The element of index \(6\) belongs
to \(K'\), and the successive conjugation differences
with indices \(40,6\) still give a nonzero map.
Thus \(T\rtimes K\) has order \(8192\) and derived
length three.

It has a faithful cubic module of dimension \(13\),
obtained as follows. In \(U\oplus U\), with coordinate
indices starting at zero, take the orbit span \(V_0\)
of the vector at index \(15\) under the two diagonal
generators and the block translation \(f\). The orbit
span has dimension \(20\). Form the span of the
translates of the coordinate functional at index
\(4\), restrict it to \(V_0\), and quotient \(V_0\)
by the joint kernel of those restricted functionals.
The restricted dual span has dimension \(13\).
Enumeration of the three induced generators on the
quotient gives \(8192\) matrices, so faithfulness
survives. The chosen second-derived displacement
still has rank one on the quotient.

I tested the maximal restricted split extension using
this 13-dimensional module on both diagonal blocks.
Its maximal off-diagonal module has dimension \(24\),
and successive commutator spaces have dimensions
\(14,1,0\). Thus this particular second split extension
stays at derived length three.

For reproducibility, for each of the 32 diagonal
elements \(g\) use the affine coset of the eight
translation directions. It suffices to check the
quadratic equation for translation parameters of
Hamming weight at most two, a total of
\(32(1+8+\binom{8}{2})=1184\) constraints on the
\(169\) off-diagonal coordinates. The displacement
is affine-linear in the parameters, and a binary
polynomial of degree at most two is determined by
those evaluations. After taking the common kernel,
compute each commutator space as the invariant span
of the conjugation differences by generators of the
corresponding derived subgroup. The base derived
subgroups have orders \(512,2,1\).
This checks the full extension for these fixed
diagonal modules, leaving other modules and nonsplit
extensions open.

### A universal bimodule tests all split cubic extensions of a fixed group

Let \(R\) be the universal cubic group-algebra quotient
for a finite exponent-four group \(G\). Put
\(C=R\otimes R^{\mathrm{op}}\). With \(x_g=g-1\) in
\(R\), write
\[
  q_g=x_g^2\otimes1+x_g\otimes x_g+1\otimes x_g^2.
\]
Let \(Q=C/\sum_g C q_g\), a cyclic left \(C\)-module
or equivalently an \(R\)-bimodule, with generator \(q\)
the class of \(1\). Take
\(T=\operatorname{span}_{\mathbb F_2}\{gqg^{-1}:g\in G\}\).
The diagonal conjugation by \(h\) permutes the
relations \(q_g\), so every \(q_g\) kills all of \(T\).

For every allowed map \(f:W\to U\) of cubic modules,
there is a bimodule map from \(Q\) to
\(\operatorname{Hom}(W,U)\) carrying \(q\) to \(f\).
Left and right multiplication on Hom are given by
the target and source actions, and the block equations
are precisely \(q_g f=0\). Restricting the map to \(T\)
gives the conjugation span of \(f\).
Conversely, \(Q\) and \(R\) can be used as diagonal
modules with their left \(R\)-actions. Each \(t\in T\)
gives the off-diagonal map \(w\mapsto tw\), which is
injective as a map from \(T\) into Hom by evaluation
at \(w=1\). All block equations hold by construction.

If \(G\) has a faithful cubic module, the left action
on \(R\) is faithful. In that case the split group
\(T\rtimes G\) is a faithful cubic group. For every other
allowed translation module, each vector generates a
conjugation module that is a quotient of \(T\). The
successive module commutator spaces are sums of the
corresponding spaces from these cyclic conjugation
modules. Therefore one universal test decides whether
*any* split cubic block extension of the fixed group
can increase derived length. If \(G\) has derived
length \(d\), take
\(T_0=T\), \(T_{i+1}=[T_i,G^{(i)}]\).
The increase is possible exactly when \(T_d\ne0\).
The universal calculation can be larger than tests
on two fixed modules, but it does not require guessing
which modules to use.

For the order-8192 group, let \(V\) be the reduced
13-dimensional module and \(F\) the original
30-dimensional block module. Using the same
quadratic sampling method as before gives the
following translation module dimensions and
successive commutator dimensions:

| Target module | Source module | Dimensions |
| --- | --- | --- |
| \(V\) | \(V^*\) | \(27,16,1,0\) |
| \(V\) | \(F\) | \(53,33,3,0\) |
| \(F\) | \(F\) | \(171,102,3,0\) |

All three particular extensions therefore stay
at derived length three. The universal bimodule
test remains to be run for this group.

### The universal test rules out an increase for the order-8192 base

For the order-8192 cubic group above, the universal cubic
group algebra \(R\) has dimension \(36\) over
\(\mathbb F_2\). Its universal split-extension bimodule
\(Q\) has dimension \(82\), and the conjugation span
\(T\) of the universal map has dimension \(29\).
The successive dimensions of
\([T,G]\), \([[T,G],G']\), and
\([[[T,G],G'],G'']\) are \(28,12,0\).
Thus no split cubic block extension of this fixed
group increases its derived length, regardless of
the chosen cubic diagonal modules.

The binary calculations can be reproduced with
generator closure instead of enumerating all pairs
of group elements. Enumerate the matrices from the
three generators of the faithful 13-dimensional
action in the previous construction. In the group
basis the span of the norm vectors \(n_g\) initially
has rank \(3648\). Close a row basis under left
multiplication by the three generators. The resulting
rank is \(8156\). The initial space was invariant
under conjugation, so its left-ideal closure is also
right-invariant and is the full cubic ideal.

For \(Q\), take the tensor basis of the resulting
36-dimensional quotient with its opposite. The
relation vectors \(q_g\) initially span dimension
\(429\). Close a row basis under left multiplication
by each group generator in the first factor and by
each opposite group generator in the second factor.
The resulting rank is \(1214\) out of \(1296\).
In the quotient, take the orbit span of the unit
tensor under simultaneous conjugation using the
three generators. Compute each commutator module
by closing the differences by generators of the
corresponding derived subgroup. The derived base
orders in these steps are \(512,2,1\).
This rules out one branch of the search. Nonsplit
extensions and other derived-length-three base
groups remain possible.

### A finite universal algebra tests nonsplit cubic block extensions

Suppose \(G\) has faithful cubic modules and let \(R\)
be its universal cubic group algebra. Choose group
generators \(g_1,\ldots,g_k\), let
\(F=\mathbb F_2\langle X_1,\ldots,X_k\rangle\) be the
free unital associative algebra, and put
\(L=\ker(F\to R)\), where \(X_i\mapsto g_i\).
Consider \(B_0=F/L^2\). Its ideal \(L/L^2\)
is square-zero, and its quotient is \(R\).

This algebra is finite-dimensional. If \(r=\dim R\),
choose \(r\) basis words including \(1\).
For each basis word \(w\) and generator \(X_i\),
take the relation \(wX_i\) minus the expansion of
its image in the basis. These \(kr\) elements
generate \(L\) even as a right ideal: repeatedly
expand prefixes of any word by appending one
letter at a time, keeping each error term as
a relation followed by a suffix. The errors
vanish in \(R\), and any element of \(L\) has
zero final basis expansion. Thus \(L/L^2\)
is generated as a right \(R\)-module by at most
\(kr\) elements and has dimension at most \(kr^2\).

The images of the \(X_i\) in \(B_0\) are units,
since \(X_i^4-1\) is in the square-zero ideal.
Let \(E_0\) be their finite generated unit group.
Quotient \(B_0\) by the two-sided ideal generated
by all \((e-1)^3\), \(e\in E_0\), to obtain \(B\).
These generators lie in \(L/L^2\), so \(B\)
still maps onto \(R\). The image \(E\) of
\(E_0\) in \(B\) has a faithful cubic block action
by left multiplication, with the image of
\(L/L^2\) as invariant subspace and \(R\) as
quotient. The two diagonal actions factor through
\(G\), and the quotient action on \(R\) is faithful.

For any cubic block extension with diagonal quotient
\(G\), choose lifts of the \(g_i\). Evaluation on
the lifts sends \(L\) into the strictly off-diagonal
block, so it kills \(L^2\). It also kills every norm
relation used to define \(B\), because the lifts
generate a cubic group. Consequently the subgroup
generated by those lifts is an image of \(E\).
This gives a finite universal test for the
nonsplit contribution.

To combine it with the split test, write a general
extension as \(K H\), where \(K\) is the additive
translation kernel and \(H\) is generated by the
chosen lifts. Its derived subgroups are
\(K_i H^{(i)}\), where \(K_0=K\) and
\(K_{i+1}=[K_i,H^{(i)}]\). This follows by taking
commutators in the product with the normal abelian
subgroup \(K_i\). If the universal split test
vanishes at depth \(d\), then \(K_d=0\) for any
such extension: the allowed translations satisfy
the same homogeneous block equations by subtracting
the cube equations for two lifts of a diagonal
element. Thus in this case an increase beyond
derived length \(d\) is possible exactly when
\(E^{(d)}\ne1\). For the order-8192 base,
\(k=3\) and \(r=36\), so \(B_0\) has dimension
at most \(3924\) before the norm relations.
The nonsplit test itself has yet to be computed.

### Schreier reduction makes the nonsplit test computational

The universal off-diagonal problem can be evaluated
without enumerating the universal lift group. Let
\(C=R\otimes R^{\mathrm{op}}\) and use the square-zero
bimodule \(C^k\) in a triangular algebra with both
diagonal entries in \(R\). Lift \(g_i\) with normalized
off-diagonal coefficient \(e_i\), the \(i\)-th basis
generator of the free bimodule. A normalized pair
\((g,t)\) denotes the block with off-diagonal \(tg\),
so multiplication is
\[
  (g,t)(h,u)=(gh,t+gug^{-1}).
\]
Any system of lifted block generators is an image
of this system by assigning their normalized maps
to the \(e_i\). The free presentation of the previous
argument can therefore be replaced by this concrete
triangular algebra.

Choose one lift \(t_g\) per base element by a
breadth-first traversal of its Cayley graph.
The additive kernel before imposing norms is the
span \(K\) of the Schreier defects
\(t_g+ge_i g^{-1}+t_{gg_i}\) of its directed edges.
The whole off-diagonal fibre over \(g\) is
\(t_g+K\). For each conjugacy class representative
\(g\) impose the cubic block equation on \(t_g\)
and homogeneously on a basis of \(K\); then close
the relations under the bimodule actions of \(R\).
The fibre condition is linear in its off-diagonal
input, and conjugating a lifted element transports
its cubic norm to the conjugate fibre. Thus these
constraints enforce the norms on every lift.

For the order-8192 base, the Schreier span before
imposing norms has dimension \(751\) in the
\(3888\)-dimensional free bimodule, and there are
\(188\) base conjugacy classes. The cubic relations
generate a submodule of rank \(2565\). Modulo it
the Schreier kernel has rank \(29\) and the ambient
triangular algebra has dimension \(36+3888-2565=1359\).
This gives a universal cubic lift group of order
\(8192\cdot 2^{29}\) without listing its elements.

### The graded trilinear relations alone leave the third derived word

The degree-eight multilinear calculation with just
\(T_3(X,Y,Z)=0\) on Lie inputs is complete. In the
binary space with basis the \(8!=40320\) permutation
words, generate the relation space by
\[
  p\,T_3(a,b,c)\,q
\]
where \(p,q\) are words, possibly empty, and \(a,b,c\)
are right-normed Lie words. The five lists of letters
partition the eight distinct letters; each Lie input
is nonempty. Right-normed words suffice to span the
multilinear Lie inputs, by the Jacobi identity.

Enumerate a permutation and four cuts giving the
five successive blocks \(p,a,b,c,q\). Retain one order
for the three Lie blocks by requiring their initial
letters to increase. Expand the Lie brackets as binary
sums and \(T_3\) as the six orders of its three inputs.
On binary elimination the relation space has rank
\(38009\). The balanced third derived Lie word on
the eight letters has nonzero remainder in this
space. Thus the trilinear relations with Lie inputs
alone do not prove this word vanishes. The calculation
does not include other consequences of the filtered
group identities, so it leaves open whether the word
survives in an actual cubic action.

### The universal nonsplit lift also has derived length three

For the order-8192 base, the derived-series computation
on the universal cubic lift group \(E\) gives:

| Subgroup | Order of image in the base | Rank of translation kernel |
| --- | ---: | ---: |
| \(E\) | 8192 | 29 |
| \(E'\) | 512 | 27 |
| \(E''\) | 2 | 13 |
| \(E'''\) | 1 | 0 |

To compute these entries, represent a subgroup by
one normalized coefficient per projected element
and the binary span of the Schreier defects from
its generator edges. This gives an exact membership
test: at projection \(g\), subtract the stored
coefficient for \(g\) and reduce against the
translation span. To pass to the derived subgroup,
start with the pairwise commutators of the current
generators and close their generated subgroup under
conjugation by the current generators, using that
membership test. Each nonmember is added as a
generator and the projected lifts and Schreier
span are recomputed. The successive derived groups
needed \(20,14,0\) generators in this computation.
Since projection order and kernel rank determine
subgroup order, the final row proves \(E'''=1\)
without enumeration of \(E\).

The split test already gave zero at depth three
for all possible translation modules for this
base. In any nonsplit cubic block extension,
the third derived subgroup is the product of the
depth-three module commutator space and the third
derived subgroup of the group generated by chosen
lifts. The former vanishes by the split test and
the latter is an image of \(E'''=1\). Hence neither
split nor nonsplit cubic block extensions of this
fixed base can increase derived length. This
conclusion concerns two-block representations with
the given diagonal quotient. It does not cover
other base groups or extensions without such a
block realization.

### A cyclic final derived term reduces the last lift test to one action

For a block extension \(E\to G\) with additive kernel
\(V\), suppose the last nontrivial derived subgroup of
\(G\) is cyclic, generated by \(z\) in degree \(d-1\).
Put \(W=V\cap E^{(d-1)}\). Then
\[
  E^{(d)}=(\alpha_z-I)W,
\]
where \(\alpha_z\) denotes conjugation on the
translation module. Indeed \(E^{(d-1)}\) is generated
by \(W\) and a single lift of \(z\). The translations
commute, and the commutators with that lift are
exactly its displacement images on \(W\).
This image is invariant under the lift and normal
in \(E^{(d-1)}\). The lift chosen does not affect
the action on the abelian kernel. Thus it suffices
to compute the translation kernel one step before
the last derived subgroup, and test this one
linear operator there.

For the universal nonsplit lift of the order-8192
base, \(z\) has displacement rank two on the full
29-dimensional translation kernel. This comes from
applying the single conjugation by \(z\) minus the
identity to a binary basis of the reduced Schreier
span. Yet it fixes the 13-dimensional kernel in
\(E''\) pointwise, as the preceding derived result
requires. So the vanishing at degree three is not
a consequence of \(G''\) acting trivially on the
entire translation kernel. It depends on which
translations occur in the second derived subgroup.

More generally, if the final derived subgroup of
\(G\) is abelian with generators \(z_1,\ldots,z_r\),
the last commutator subgroup is generated by the
images \((\alpha_{z_i}-I)W\) and the pairwise
commutators of chosen lifts of the \(z_i\),
closed under the action of the lifts. For a
cyclic final term the second source is absent.

### A minimal cubic counterexample has an elementary abelian diagonal action

Suppose a finite faithful cubic group of derived length at
least four exists, and choose one of smallest order, denoted
by \(H\). There is a nonidentity central involution
\(c\in H'''\). Indeed \(H\) is a finite 2-group and
every nontrivial normal subgroup meets its center
nontrivially. Take an involution in that intersection.

On the faithful cubic module \(V\), put
\(U=\operatorname{im}(c-I)\). It is \(H\)-invariant,
and \(c\) acts trivially on both \(U\) and \(V/U\),
since \((c-I)^2=0\) and its image is \(U\).
Thus the joint diagonal action on \(U,V/U\) has
smaller order than \(H\). It is cubic, so by
minimality its image \(G\) has derived length at
most three. The kernel of the diagonal action is an
additive group of upper-block maps and is abelian.
It follows that \(G\) has derived length exactly
three, \(H\) has derived length exactly four, and
\(H\) is a cubic two-block extension of \(G\).

There is an additional restriction on its upper
diagonal action. For any \(h\in H\), the central
involution \(c\) commutes with \(h\). Subtracting
the two cubic norm identities for \(h\) and \(ch\)
gives \((h^2-I)(c-I)=0\), so every square of \(H\)
acts trivially on \(U\). Thus the action of \(G\)
on \(U\) factors through \(G/G^2\), which is
elementary abelian. Equivalently, \(c-I\) induces
a surjective intertwiner \(V/U\to U\), and the
block equation on this translation forces the
square of each upper displacement to vanish.

Consequently, a proof excluding derived length four
in these minimal examples only needs to exclude
cubic block extensions of derived-length-three
bases with elementary abelian upper action. For
the universal split test in this restricted class,
the left algebra in the tensor construction may
be taken as \(\mathbb F_2[G/G^2]\) and the right
algebra as the universal cubic group algebra.
For the nonsplit test, one may likewise use
these two diagonal quotients when normalizing
the lift defects. This reduces the algebra size
without assuming a split extension or passing to
a nonfaithful quotient of the proposed counterexample.

### Split extensions with elementary abelian upper action stop at depth three

Let \(M\rtimes G\) be a split cubic block extension,
and suppose the upper action of \(G\) is elementary
abelian. Then \(G''\) centralizes the whole translation
module \(M\). Consequently the extension has derived
length at most the maximum of three and the derived
length of \(G\).

For each \(g\in G'\) the upper displacement is zero.
The cubic block equation on \(f\in M\) therefore
reduces to \(f(g_W-I)^2=0\), or \(f g_W^2=f\).
Thus the lower action of every square from \(G'\)
fixes \(f\) under right multiplication. The squares
of \(G'\) generate a subgroup containing \(G''\)
because its quotient has exponent at most two and is
abelian. The upper action of \(G''\) is trivial, so
\(G''\) fixes \(f\) under conjugation as well.

The translation part of the third derived subgroup
of the split extension is formed by taking successive
commutators with \(G,G',G''\). The last commutator
vanishes because \(G''\) centralizes all of \(M\).
In particular, the minimal-counterexample reduction
above leaves only nonsplit two-block extensions
of a derived-length-three base. This rules out the
split route for the entire restricted class, without
a calculation for each individual base.

### A nonsplit counterexample needs a noncyclic final diagonal term

The elementary-upper-action argument also applies
to the translation kernel \(M\) of a nonsplit cubic
block extension \(E\to G\). For any diagonal element
\(g\), subtracting the cubic block equations of two
lifts that differ by a translation gives the same
homogeneous equation on the difference. Multiplying
on the right by the inverse of the lower diagonal
action puts the translation into its normalized
coordinate. Thus for \(g\in G'\) every translation
still satisfies \(f(g_W-I)^2=0\). It follows that
\(G''\) centralizes all of \(M\), without a splitting
assumption.

Now suppose \(G\) has derived length three. The group
\(E''\) maps onto the abelian group \(G''\).
Its translation kernel \(M\cap E''\) is central in
\(E''\), since the action of \(E''\) on translations
comes from \(G''\). If \(G''\) is cyclic, a single
lift generates \(E''\) together with this central
kernel, so \(E''\) is abelian. Hence \(E'''=1\).

In general the obstruction is an alternating
commutator pairing
\[
  (G''/2G'')\times(G''/2G'')
    \longrightarrow M\cap E'',
\]
obtained by taking commutators of lifts in \(E''\).
It is well-defined because the kernel is central;
it factors through the quotient by doubles because
the translation kernel has exponent two. Its image
generates \(E'''\). The pairing is equivariant
under the ambient action by conjugation. Thus the
minimal-counterexample reduction requires a
noncyclic \(G''\) and a nonzero such pairing.
This explains in particular why the order-8192
base, whose final derived subgroup is cyclic,
cannot give a minimum-order counterexample via
the restricted upper action.

### The upper block of a smallest counterexample can be one-dimensional

In the minimum-order reduction, \(U=\operatorname{im}(c-I)\)
is a nonzero module for a finite 2-group in
characteristic two. Choose an invariant subspace
\(U_0<U\) such that \(U/U_0\) has dimension one.
Such a quotient exists by taking a fixed line in
the dual module. Then \(c\) still acts nontrivially
on \(V/U_0\), since the image of its displacement
is \(U/U_0\). The image of \(H\) on this quotient
therefore still has nontrivial third derived subgroup.
It is cubic, and minimum order forces this action
to be faithful.

Replacing the original module by this quotient
makes the upper diagonal block one-dimensional
and trivial. In particular the left algebra for
a universal nonsplit test can be taken to be
\(\mathbb F_2\), with just one right regular
factor per generator instead of a tensor of
two diagonal algebras. The exact block constraint
on a chosen lift \((g,f)\) now reads
\[
  f(g_W-I)^2=0.
\]
Thus for excluding minimal counterexamples it
suffices to study cubic affine actions after
duality, with this condition on every lifted
element and the nonzero commutator pairing
described above. The reduction does not require
the block extension to split.

### Direct products of cyclic final terms do not produce the missing pairing

Consider a cubic block extension \(E\to G\) with
elementary abelian upper action and translation kernel
\(M\). Suppose \(G=\prod_i G_i\), with each \(G_i\)
of derived length at most three and each \(G_i''\)
cyclic. Then \(E'''=1\), even if \(G''\) itself
is not cyclic.

Let \(E_i\) be the preimage of \(G_i\).
For \(i\ne j\), the lower displacements of \(G_i'\)
and \(G_j'\) have zero pairwise products. Indeed
the roots from different factors commute, so any
two square displacements from different factors
multiply to zero. A displacement of an element
of \(G_i^2\) expands into sums of nonempty
products of square displacements, and likewise
for \(G_j^2\). The factors commute across the
two groups, so each product between those
two sums vanishes. Use \(G_i'\le G_i^2\)
and \(G_j'\le G_j^2\) to obtain the assertion.

Fix \(i\ne j\) and put \(M_j=[M,E_j']\).
This is invariant under \(E_iE_j\). The upper
action of \(G_i'\) and \(G_j'\) is trivial,
so their conjugation displacements on \(M\)
are given by right multiplication by lower
displacements, up to inversion. The preceding
zero products give \([M_j,E_i']=1\).

Modulo \(M_j\), conjugation by \(b\in E_j'\)
is trivial on translations. For each fixed
\(a\in E_i\), it sends \(a\) to \(a\) times
a translation since the diagonal factors commute.
The two conjugations by any \(b_1,b_2\in E_j'\)
therefore commute on the coset \(aM\) modulo
\(M_j\). This gives \([E_i,E_j'']\le M_j\).
Now an element of \(E_j''\) conjugates each
element of \(E_i'\) by multiplying it by an
element of \(M_j\), which centralizes \(E_i'\).
It fixes their commutators and hence centralizes
\(E_i''\).

Each \(E_i''\) is abelian by the cyclic-final-term
argument and centralizes \(M\). Also
\(E''\le (\prod_i E_i'')M\), since \(E'\)
is contained in \((\prod_i E_i')M\) and all
cross-factor commutators project trivially.
Thus \(E''\) is abelian. Taking products of
cyclic-final-term bases can make \(G''\)
noncyclic, but cannot create the needed
commutator pairing in an affine cubic lift.

### An indecomposable cubic base with a two-dimensional final derived term

Use four letters \(x_1,\ldots,x_4\) over \(\mathbb F_2\).
Start with the free nonunital associative algebra and
kill every word with a repeated letter. Impose
\(T_3(a,b,c)=0\), the sum of all six orders of three
words, for nonempty words \(a,b,c\) on pairwise disjoint
letters. The resulting algebra has cube zero:
in the cube of any sum of words, terms with an
overlapping letter vanish, and all other terms group
into the six-term relations. It is graded and has
no words of degree greater than four.

For distinct \(i,j\), let \(\phi_{ij}\) be the parity
of the terms of a degree-four sum in which \(x_i\)
immediately precedes \(x_j\). This functional kills
the imposed relations in degree four, including
their left and right multiples. If the tested letters
lie inside one word of a polarization, the
adjacency occurs in all six orders or none.
If it spans two words, putting those words
consecutively in the specified order has two
possibilities. If it spans a fixed external
prefix or suffix and one of the three permuted
words, specifying the boundary word again leaves
two possibilities. These cases account for
every occurrence.

In degree four now quotient by the intersection
of the kernels of \(\phi_{12}\) and \(\phi_{13}\).
This is an ideal because the top degree
annihilates the positive-degree algebra. Let
\(A\) be the resulting algebra and let \(G\)
be the subgroup of \(1+A\) generated by
\(1+x_1,\ldots,1+x_4\). Left multiplication
on the unitization is a faithful cubic action.
The two balanced group commutators with
partitions \(12\mid34\) and \(13\mid24\)
have displacements equal to their degree-four
Lie brackets. Their \((\phi_{12},\phi_{13})\)
values are respectively \((0,1)\) and \((1,0)\):
an adjacency inside one pair occurs an even
number of times, while a specified ordered
adjacency crossing the two pairs occurs once.
Thus \(G''\) is elementary abelian of rank
exactly two, since it is contained in the
two-dimensional top degree. In particular
\(G\) has derived length three.

This base is directly indecomposable. Its
Frattini quotient is the full four-dimensional
degree-one space: the four indicated generators
give the upper bound four, and degree-one
displacement gives the matching elementary
abelian quotient. Two elements with independent
degree-one images cannot commute. Their leading
commutator is the exterior product of the
images in degree two, where there are no
relations among distinct-letter monomials.
In a nontrivial direct product, nonzero
Frattini images from the two factors would
be independent and would lift to commuting
elements, a contradiction.

The unitization has dimension \(39\).
The positive degrees have dimensions
\(4,12,20,2\): in degree three each of the
four triples contributes six words modulo
one full polarization, and the two
degree-four functionals are independent.
This supplies an explicit base with the
required noncyclic final term for the
nonsplit affine test. The pairing in that
test has not yet been computed.

### The squarefree base has order \(2^{20}\) and a 26-dimensional action

The squarefree construction admits a smaller faithful
module. In each positive degree \(k\), quotient the
algebra by the vectors \(v\) for which
\(\phi_{12}(p v q)=\phi_{13}(p v q)=0\) for all word
contexts \(p,q\) of total length \(4-k\), allowing
either context to be empty. This is a graded
two-sided ideal: multiplying a vector by a word
simply adds that word to the appropriate context
in the test. The two top-degree values are preserved.

Binary elimination against these contexts reduces
the unitization from dimension \(39\) to \(26\).
One can check that the group action is still
faithful without enumerating all elements. Use
binary coordinates ordered by degree and maintain
one group element for each leading coordinate
in a collected basis. To reduce another group
element, left-multiply by the inverse of the
matching basis element until it is identity or
has a new leading coordinate. Start with the four
generators and close the list under squares and
pairwise commutators. These operations increase
leading depth, so collecting in increasing
coordinate order gives unique binary normal
forms when the list stabilizes. In both algebras
the respective counts of basis elements with
leading degrees \(1,2,3,4\) are \(4,6,8,2\).
Thus the original group and its quotient action
both have order \(2^{20}\). The derived subgroup
orders from the same collection are \(2^{16},4,1\).

Neither fixed module can yield derived length
four in an affine cubic lift. In any one-dimensional
trivial-upper-block extension using either module
as the lower block, a product of displacement
matrices has top-right block equal to the first
row displacement followed by the remaining lower
displacements. The lower algebra has fifth power
zero, so every product of six displacements is
zero in the full block algebra. The third derived
subgroup has displacements of degree at least eight,
so vanishes. This recognizes the obstruction for
these diagonal modules before solving any lift
relations. A different cubic representation of
the same abstract base could have a deeper
augmentation filtration and is not covered.

### The cubic tensor-square quotient is also too shallow

Let \(R\) be the reduced 26-dimensional unitization
from the squarefree construction, with graded dimensions
\(1,4,11,8,2\). On \(R\otimes R\) take diagonal left
multiplication by \(G\). For \(g=1+x\) its cubic
displacement is left multiplication by
\[
  x^2\otimes x+x\otimes x^2.
\]
Let \(N\) be the sum of the images of these norms over
all \(g\in G\). It is invariant under the diagonal
action, since the norms are conjugated into one
another. Thus \((R\otimes R)/N\) is the largest
quotient of this tensor action that is cubic.
It is still faithful: applying augmentation on the
second factor maps equivariantly onto the original
faithful action, killing every norm image.

The norm images from just the words of length two
in the four original involutions already contain
the entire tensor tail of total degree at least
seven. In the 676-dimensional tensor basis, form
the right multiples of each \(x^2\otimes x+x\otimes x^2\)
by each tensor basis vector. The resulting binary
row rank is \(277\) for words of length at most
two, and the 36 tensor coordinates of total degree
at least seven have zero remainders. Using words
of length at most three gives rank \(402\) and
kills the entire tail of degree at least six.
Using words of length at most four gives rank
\(441\) and leaves only two dimensions of the
degree-five-and-above tail.

For reproducibility, enumerate distinct products
of the generators by length, starting with the
identity. For each product subtract \(1\), square
the displacement in the algebra \(R\), and form
the two tensor summands. Binary elimination of
their right multiples gives the ranks above.
Only a subset of the full group norms is needed
for these upper bounds on surviving tails.

Thus even this potentially deeper tensor-square
construction does not support a derived-length-four
affine lift. Positive-degree displacements raise
total tensor degree by at least one, so the
vanishing of the degree-seven tail suffices by
the earlier block-length argument. Other tensor
constructions and other cubic actions of the
abstract base remain open.

### The tensor cube still has no seventh augmentation power

For the reduced squarefree unitization \(R\), consider
diagonal multiplication on \(R^{\otimes3}\).
Writing \(g=1+x\), its norm is multiplication by
the sum of the tensors in \(\{1,x,x^2\}^{\otimes3}\)
that contain at least one \(x\) and one \(x^2\).
Indeed the norm is the sum of the tensor cubes of
\(1,1+x,1+x^2,1+x+x^2\); expanding in characteristic
two cancels exactly the terms missing one type.

Take only the norms for words of length at most
three in the four original generators. Their right
multiples span a binary right ideal of rank
\(13406\) in the \(17576\)-dimensional tensor
algebra. A raw total-degree test still leaves
\(43\) dimensions of the degree-seven-and-above
tail modulo this ideal. But this tail is larger
than the image of the diagonal augmentation powers.

To test the actual diagonal powers, start with the
unit tensor and repeatedly take the span of right
multiples by the four diagonal generator
displacements. This operation is well-defined
modulo the sampled right ideal. The dimensions
for word lengths one through eight are
\[
  4,\ 12,\ 30,\ 84,\ 139,\ 53,\ 0,\ 0.
\]
Thus every product of seven diagonal generator
displacements lies in the sampled right ideal.
The full cubic norm submodule is a right ideal as
well and contains the sampled ideal. Hence those
products act trivially on the largest cubic
quotient of the tensor cube, on every vector and
not only on the unit tensor. As before the
augmentation ideal is generated by generator
displacements, so its seventh power is zero.
An affine lift with this lower module therefore
cannot have a nontrivial third derived subgroup.

### Adjoint groups of cube-zero algebras are center-by-metabelian

Let \(C\) be the associative commutator ideal of a
cube-zero algebra \(A\) in characteristic two.
The ordered-adjacency argument above gives also
\([C^2,A]=0\), not only \(C^3=0\).
To prove this, use distinct letters in a product
of two simple commutators with arbitrary words
in the intervening positions, and take its
additive commutator with one new letter.
The constant functional vanishes by parity.
If an ordered adjacency indicator uses neither
occurrence of the new letter, its values in
the two orders cancel. If it uses the new
letter, the other tested letter touches at
most one of the two commutator pairs. Swapping
the letters of an untouched pair preserves
the test, pairing the terms. The full dual
span of the multilinear component therefore
annihilates the commutator. Substitution and
linearity give \([C^2,A]=0\) in general,
including over \(\mathbb F_2\) by the same
multilinear descent. [Lopatin, Lemma 5 and Theorem 1](https://arxiv.org/abs/math/0606519)

Since \((1+A)''\subseteq 1+C^2\), the second
derived subgroup is central. Thus using more
generators in a cube-zero algebra cannot give
a noncentral final term for this approach.
A cubic group action whose displacement algebra
does not satisfy the full cube identity remains
a possible way to reach that case.

### A cubic group of order \(2^{17}\) with noncentral second derived subgroup

In the previously computed 82-dimensional universal
bimodule \(Q\), write \(a,b,c\) for the three generators
of the order-8192 base in their construction order:
the two diagonal generators and then the translation.
Restrict to \(K=\langle b,ca\rangle\). Its order is
\(256\), its derived subgroup has order \(16\), and
\(K''=1\). The conjugation span \(T_K\) of the universal
map \(q\) under \(K\) has dimension \(15\), and the
dimensions of \(T_K,[T_K,K],[[T_K,K],K']\) are
\(15,14,5\). Commuting the last space with \(K\)
gives a nonzero space of dimension one. In particular
this split cubic group has a noncentral second
derived subgroup.

There is a smaller faithful realization of the example.
In \(Q\), use the quotient coordinates indexed by
nonpivot tensor coordinates in increasing order.
The tensor coordinates are ordered by the first
basis factor and then the second, each in increasing
nonpivot order. Both binary eliminations use the
highest occupied bit as pivot. Let \(\lambda\)
be the sum of coordinate functionals \(54,58\),
counting from zero. Quotient \(Q\) by the joint
kernel of every left and right \(R\)-translate of
\(\lambda\). This is a bimodule quotient. The
span of those functionals has dimension \(18\).
The respective dimensions of the images of
\(T_K,[T_K,K],[[T_K,K],K']\) and its commutator
with \(K\) are \(9,8,3,1\).

For a block realization, on the lower diagonal
use the span \(R_K\subseteq R\) of the elements
of \(K\), acting by left multiplication. It has
dimension \(16\) and the action is faithful
because it contains the unit. On the upper
diagonal use the submodule of the above
bimodule quotient spanned by the images of
\(K T_K R_K\). It has dimension \(17\).
The nine-dimensional translation module
embeds into the allowed maps between these
diagonals by \(t\mapsto(w\mapsto tw)\), since
evaluation at the lower unit recovers \(t\).
Thus the resulting cubic group has order
\(256\cdot2^9=2^{17}\) on a faithful module
of dimension \(33\). Its second derived
subgroup has rank three and is noncentral;
its third derived subgroup is trivial because
the base is metabelian and the translation
term in the second derived subgroup is abelian.

All dimensions here use the same generator
closure in binary row spaces as the universal
split test. The additional quotient uses the
closure of \(\lambda\) under the duals of
left and right multiplication by the original
three generators. This is a new candidate
base for the nonsplit affine test, now with
both noncyclic and noncentral final term.

### In a cubic affine lift the derived subgroup centralizes translations

For a cubic extension with trivial upper block, the
homogeneous equation on every translation row \(f\)
is \(f(g-I)^2=0\) for **all** diagonal elements \(g\).
Thus the translation kernel is centralized by the
square subgroup of the diagonal group, and in
particular by its derived subgroup. This holds
without any splitting assumption, by subtracting
the equations for two lifts as before.

If \(E\to G\) is such a lift with kernel \(M\), then
\(E'\) is a central extension of \(G'\) by
\(M\cap E'\). If \(G'\) has class at most two,
then \(E'\) has class at most three. In a group
of class at most three the second derived subgroup
is trivial, since the commutator of two elements
of the second lower-central subgroup lies in
the fourth. Hence \(E'''=(E')''=1\).
Thus an affine base for a minimum-order
derived-length-four candidate must have \(G'\)
of class at least three. Noncentrality of \(G''\)
in all of \(G\) alone is insufficient.

This disposes of the order-\(2^{17}\) candidate
above without needing its universal group
algebra. In its notation \(G'=T_1\rtimes K'\)
and \(G''=T_2\), with \(T_1,T_2\) taken in
the reduced translation module. The binary
action test on \(T_2\) gives
\[
  \dim[T_2,K]=1,\qquad \dim[T_2,K']=0.
\]
It follows that \(G''\) is noncentral in \(G\)
but central in \(G'\), which has class two.

For the larger universal split group
\(T\rtimes G_0\) over the order-8192 base
\(G_0\), the same commutator-space calculation
instead gives \(\dim[T_2,G_0']=1\).
So its derived subgroup has class at least
three and the new obstruction does not rule
out using it as a base. The surviving movement
can guide the search for a smaller subquotient.

The larger example can be reduced from translation
dimension \(29\) to \(21\) while retaining the
class-three derived subgroup. In the 82-dimensional
bimodule use the functional of binary mask
\(\mathtt{0x800000040000}\) in the preceding
nonpivot coordinate order. Quotient by the joint
kernel of its left and right translates. The
dual span has dimension \(33\), and the dimensions
of the images of \(T,T_1,T_2,[T_2,G_0']\) are
\(21,20,8,1\). The resulting split cubic base
has order \(2^{34}\). The unique nontrivial
element of \(G_0''\) centralizes \(T_1\) by the
same binary action test, so the one-dimensional
\([T_2,G_0']\) is the entire commutator of the
second and first derived subgroups of the split
base. This line is fixed, making the derived
subgroup class exactly three. The second derived
subgroup itself is elementary abelian of rank
nine. This candidate meets the class obstruction,
although its order makes a full enumeration
unattractive.

### Square-subgroup coinvariants rule out affine lifts of the order-\(2^{34}\) base

Write this base as \(G=T\rtimes G_0\), with
\(T_1=[T,G_0]\) and \(T_2=[T_1,G_0']\).
Its final derived subgroup is \(G''=T_2\times
\langle z\rangle\), where \(z\) generates the
cyclic group \(G_0''\). Let \(E\to G\) be any
cubic affine lift with translation kernel \(M\).
The action of \(G\) on \(M\) kills \(G^2\),
as proved above.

The preimage of \(T_1\) is a central extension
by \(M\) because \(T_1\le G'\). Its commutator
pairing therefore induces a \(G_0\)-equivariant map
\[
  \Lambda^2 T_1\longrightarrow M.
\]
It factors through the coinvariants under
\(G_0^2\) since \(G_0^2\) acts trivially on \(M\).

The image of \(\Lambda^2 T_2\) in these
coinvariants is zero. To compute it, take the
20-dimensional reduced \(T_1\) and its
190 wedge coordinates. The square subgroup
of \(G_0\) has order \(1024\); it is generated
by the normal closure of the squares of the
three given generators and their pairwise
commutators. The nine generators obtained this
way act on the wedge coordinates. Eliminate
the relations \((g-I)\Lambda^2 T_1\) for
those generators, then reduce the wedges of a
basis of the eight-dimensional \(T_2\).
The quotient has dimension \(68\) and all the
tested wedges reduce to zero. Using only
\(G_0'\) gives quotient dimension \(74\)
and a one-dimensional wedge image, so
the square-subgroup action is essential
to this particular calculation.

For the other part of the final pairing,
\(z\) is central in \(G_0\) and centralizes
\(T_1\). Its commutator with lifts of \(T_1\)
defines a homomorphism \(T_1\to M\), since
both diagonal terms are in \(G'\) and hence
centralize \(M\) in the lift. The map is
\(G_0\)-equivariant: changing the lift of
\(z\) under conjugation by \(G_0\) only
multiplies it by a translation, which
commutes with the lifts of \(T_1\).
Thus the map kills \([T_1,G_0']=T_2\).

Both parts of the commutator pairing on
\(T_2\times\langle z\rangle\) therefore
vanish. The third derived subgroup of every
cubic affine lift of this base is trivial.
This avoids computing the cubic group
algebra of the order-\(2^{34}\) group itself.

### The coinvariant obstruction holds for all split cubic block descendants of the same base

Keep the order-8192 group \(G_0\) and its full
29-dimensional universal split translation module
\(T\). Set \(T_1=[T,G_0]\), \(T_2=[T_1,G_0']\),
and \(P=G_0^2\). The image of
\[
  T_2\otimes T_2\ \longrightarrow\
  (T_1\otimes T_1)_P
\]
is zero, without taking an exterior square and
without first reducing the bimodule by a chosen
functional.

For the computation, \(T_1,T_2\) have dimensions
\(28,12\). Use the \(784\) ordered tensor coordinates
from a basis of \(T_1\). Take the span of the
relations \(g(v\otimes w)-v\otimes w\) for the nine
generators of the order-\(1024\) square subgroup,
and reduce the ordered tensors of a basis of \(T_2\).
The coinvariant space has dimension \(261\) and all
tested tensors reduce to zero. As a check, on the
378 exterior coordinates the quotient dimension is
\(123\) and the image of \(\Lambda^2T_2\) is again zero.

Every translation module \(M_0\) of any split cubic
block extension of \(G_0\) is a quotient of a direct
sum of copies of \(T\), by the universal bimodule
argument. Taking successive commutator modules
commutes with this quotient. Every ordered pair of
summands therefore inherits the zero tensor image
above. This proves that the image of
\(\Lambda^2[M_1,G_0']\) in
\((\Lambda^2M_1)_P\) is zero for
\(M_1=[M_0,G_0]\). The final derived generator \(z\)
of \(G_0\) centralizes \(T_1\) by the earlier
computation, so it centralizes \(M_1\) as well.
The same equivariance argument for its mixed
pairing applies in the quotient module.

Thus no split cubic block extension of this
order-8192 base can itself serve as the base
of a cubic affine lift of derived length four.
This excludes the entire split family at once,
including translations generated by arbitrarily
many maps. Nonsplit descendants of the base
and other initial groups are outside this test.

### One universal descendant suffices for the remaining nonsplit family

Let \(E_0\) be the universal nonsplit cubic lift
of the order-8192 group \(G_0\), and retain the
universal split translation module \(T\). Any
cubic two-block extension \(B\) of \(G_0\) is
a quotient of \(D_m=T^{\oplus m}\rtimes E_0\)
for some \(m\). Indeed, chosen block lifts are
an image of \(E_0\), and a finite generating
set of the translation module gives a quotient
of a direct sum of copies of \(T\). The actions
are compatible through \(G_0\). The group \(D_m\)
is cubic: it is the fibre product over \(G_0\)
of \(E_0\) and \(m\) copies of the cubic split
extension \(T\rtimes G_0\), so use their faithful
representations in a direct sum.

Any cubic affine lift over \(B\) pulls back to
one over \(D_m\), without losing a nontrivial
third derived subgroup. The projection of the
pullback onto the original lift is surjective.
For its cubic affine representation, add a
faithful cubic representation of \(D_m\) below
the one-dimensional upper block of the original
affine representation. The resulting block
action is faithful and cubic.

In \(D_m\) the second derived subgroup is the
direct product of \(E_0''\) and the copies of
\(T_2\). Indeed the module terms are \(T_1,T_2\)
as before, and \(G_0''\) acts trivially on
\(T_1\). In an affine lift, the pairings between
the copies of \(T_2\), including each copy
with itself, vanish by the ordered tensor
coinvariant calculation. To apply it, first
take the pairing on the corresponding copies
of \(T_1\), which are in \(D_m'\) and commute
in the base, and use equivariance under \(E_0^2\).
This subgroup acts trivially on the affine
kernel and maps onto \(G_0^2\), giving exactly
the previously computed coinvariants.

The only remaining possible pairings on \(D_m''\)
are internal to \(E_0''\) or between it and a
single copy of \(T_2\). A nonzero value therefore
survives on restriction to the affine lift of
a subgroup \(T\rtimes E_0\) using just that
copy, because its second derived subgroup
contains the components being tested. If there
are no translation copies, the affine lift over
\(E_0\) can instead be pulled back along the
projection \(T\rtimes E_0\to E_0\).
Thus the single group \(T\rtimes E_0\) suffices
to test affine derived-length increases over
the entire two-block family with base \(G_0\).
The mixed pairing vanishes by a second coinvariant
calculation, so the test can be restricted further
to (E_0) itself.

### The mixed nonsplit pairing vanishes

Write (K_0=ker(E_0	o G_0)), and let (z)
generate (G_0''). The rank of (z-1) on the
29-dimensional (K_0) is 2. Thus (K_c=K_0^z)
has dimension 27. Let (A=K_c E_0'').
This is a normal abelian subgroup of (E_0).
Indeed (K_c) commutes with (E_0''), which is
itself abelian, and the action on (K_0) factors
through (G_0), where (z) is central. For a lift
(sin E_0'') of (z), the coordinate calculation
gives (s^2=1). Hence (A) is elementary abelian
of rank 28. It commutes with (T_1) since
(z) acts trivially there.

In (D=T
times E_0) the subgroup
(A	imes T_1) lies in the subgroup (D^2)
generated by squares. For (K_0) this follows
from the surjection (E_0/E_0^2	o G_0/G_0^2).
The target has rank 3 and (E_0) has three
generators, so this is an isomorphism.
The other factors belong to (D').
The affine kernel is centralized by squares,
so on (A	imes T_1) the lift commutator is
alternating and bilinear, with values in the
affine kernel. It is invariant under (E_0^2).
It therefore factors through
(igl(igwedge^2(Aoplus T_1)igr)_{E_0^2}).

For the calculation, use a nullspace basis of
(z-1) on (K_0), append (s) for the basis of
(A), and use the basis of (T_1) from the split
module. The action of a generator (g) on the
last (A)-coordinate comes from (gsg^{-1}s^{-1}in K_c).
Use the exterior-square columns of the three
generator squares and three pairwise commutators.
Insert their differences from the identity columns
into a binary echelon basis and close its span
under the three generator actions. This gives
rank 904 in an exterior square of dimension
1540, leaving 636 coinvariant dimensions.
Reduce the wedges of a basis of (E_0'')
against a basis of (T_2) by all echelon pivots.
All are zero. The internal wedges of (E_0'')
have image rank 15 in this quotient.

Thus a derived-length increase anywhere in the
two-block family would have to come from the
internal pairing on (E_0''). It would survive
restriction to the affine lift of the subgroup
(E_0subset T
times E_0). Conversely, (E_0)
itself belongs to the family. For this family the
existence question is now exactly the existence
of a cubic affine lift of (E_0) with nonzero
third derived subgroup. The rank 15 measures
the space left by the square-invariance test.

### Centralizers give a second test on the internal pairing

Let \(F\to E_0\) be a cubic affine lift with
kernel \(M\), and let \(t\in E_0''\).
In the preimage of \(C_{E_0^2}(t)\), the commutator
with a chosen lift of \(t\) takes values in \(M\).
Every element of this preimage centralizes \(M\),
so the commutator defines a homomorphism to \(M\)
that is independent of the choices of lifts. It
kills the squares and commutators of
\(C_{E_0^2}(t)\). Thus if \(a\in A\) is a square
or a commutator in this centralizer, \(a\wedge t\)
can be added to the relations on \(\Lambda^2 A\).
This relation also applies before imposing
square-subgroup coinvariance.

The basis-element tests already leave at most two
independent values of the internal pairing. For
each of the fourteen basis elements \(t\) of
\(E_0''\), enumerate the 1024 projected elements
of \(G_0^2\). The choice of representatives
is arbitrary since \(K_0\le E_0^2\); use the
original Schreier representatives. When \(t\) is
a translation, retain exactly the projected
elements that fix it. For the lift \(s\) of \(z\),
correct a representative by solving a binary
system with matrix \(z-1\) on \(K_0\). Retain a
representative in each nonempty centralizer
fiber and use the kernel of that system for
the translations in its centralizer.

Test squares of those representatives and
their commutators with the centralizer's
translation basis. Also test pairwise
commutators among the first 24 representatives
in the projected subgroup enumeration.
Keep only results in \(A\). The projected enumeration
uses breadth-first multiplication by the normal
closure of the six projected square and commutator
generators, in generation order. Reducing the
resulting wedges in the square coinvariants
gives a relation space of rank 39. Adjoining
the internal wedges raises this rank to 41.
This gives an upper bound of two on the
internal pairing, since further centralizer
relations can still lower the rank.

### The exponent-four law gives quadratic relations

For the preimage of \(A\) in \(F\), define
\(q(a)=\hat a^2\in M\). This is independent of
the lift because \(A\) centralizes the elementary
abelian kernel. The commutator pairing \(b\)
on \(A\) is its polarization:
\(q(a+c)=q(a)+q(c)+b(a,c)\).
The cubic condition in characteristic two implies
exponent dividing four. In particular, if \(x^2=a\)
in \(E_0\) with \(a\in A\), a lift of \(a\) is
\(\hat x^2\) and its square is trivial. Thus
\(q\) vanishes on all base squares in \(A\),
including squares of elements outside \(E_0^2\).

For each projected element of \(G_0\) whose square
is \(1\) or \(z\), the squares of its lifts form an
affine coset with direction \((x-1)K_0\). Intersect
this coset with \(A\). For any resulting affine
space \(a+L\), the conditions \(q(a)=q(a+\ell)=0\)
for basis elements \(\ell\) of \(L\), together
with \(b(\ell,\ell')=0\) for basis pairs, generate
the conditions on every point of the affine space.
Use these linear relations on the formal basis
values of \(q\) and the exterior coordinates of
\(b\), together with square-subgroup invariance
and conjugation by the three generators.

After the square-subgroup wedge reduction, these
quadratic constraints give a row space of rank
89, including the basis values of \(q\). Adding
the internal wedges raises the rank to 91.
The exponent-four constraints alone therefore
give an independent upper bound of two.

The two bounds leave different spaces. Close the
rank-39 centralizer relations for the fourteen basis
elements under conjugation by the original three
generators. This raises their rank to 40 in the
wedge coinvariants. Combine them with the quadratic
rows in the space that also includes the basis
values of \(q\). In the combined quotient the
internal wedge image has dimension one. In any
cubic affine lift the image of the internal
commutator pairing is therefore trivial or a
one-dimensional \(\mathbb F_2\)-space. In the
latter case it is fixed by all of \(E_0\), since
the internal pairing is equivariant and its
domain is preserved by conjugation.

The quadratic test can also use both \(A\) and
the full \(K_0\). The latter is elementary abelian
and lies in \(E_0^2\), so the same lift square and
polarization maps apply there. The two maps agree
on \(K_c=A\cap K_0\). Choose a basis of \(K_c\),
extend it to a basis of \(K_0\), and add \(s\)
as the final coordinate. Keep all exterior
coordinates within \(K_0\) and the coordinates
between \(s\) and \(K_c\). These suffice for both
polarizations. The action of \(E_0\) preserves
the common space and each of the two domains.
For projected elements squaring to the identity,
impose the quadratic vanishing conditions on
the full coset of squares in \(K_0\). For those
squaring to \(z\), intersect the coset with \(A\)
as before.

The larger wedge coinvariants have dimension 114.
The quadratic relations give rank 88 there after
including the square coordinates. Their internal
image has dimension two. Combining both sets of
quadratic rows with the centralizer relations for
the fourteen basis elements still leaves one
internal value. Its restriction to pairs of
translations in \(E_0''\cap K_0\) is zero.
Thus any remaining commutator is between the lift
of \(s\) and a lift of a translation in
\(E_0''\cap K_0\). The corresponding alternating
scalar form on \(E_0''\) has rank two.

A further necessary relation is
\(b(s,(z-1)k)=q((z-1)k)\) for \(k\in K_0\).
Indeed the commutator of the lifts of \(s\) and
\(k\) is the product of the inverse lift of \(s\)
and a conjugate of that lift. Their squares agree
and are central in the preimage of \(E_0^2\).
Conjugation by the lift of \(s\) therefore inverts
that product. Its commutator with the lift of
\(s\) is its square, giving the relation.
Imposing it for a basis of \(K_0\) still leaves
the one internal value.

### A three-generator calculation moves the third derived subgroup into degree nine

Run [check_three_generator_cubic.py](check_three_generator_cubic.py)
with Python 3 to reproduce the elimination.

In the algebra over \(\mathbb F_2\) of displacement
words on three generators, truncate at degree eight.
For every positive generator word \(g\) of length
at most five, expand \(1+g+g^2+g^3\), replacing each
generator by \(1+X_i\). Generate the two-sided ideal
of the resulting rows by closing under left and right
multiplication by each \(X_i\). Binary elimination
with the lowest-degree pivot first gives successive
graded dimensions
\[
  1,\ 3,\ 9,\ 20,\ 31,\ 33,\ 24,\ 9,\ 3 .
\]
Here the initial \(1\) is the adjoined unit.
These are dimensions for the indicated row space,
giving upper bounds in a cubic action. In particular
the nonzero dimension in degree eight by itself gives
no example of a cubic action.

The degree-two leading commutators are the three
brackets \([X_i,X_j]\). Form the three pairwise Lie
brackets of these in degree four and then their
three pairwise Lie brackets in degree eight.
All three degree-eight words reduce to zero.
Thus for any cubic group generated by three
elements, its third derived subgroup lies in
\(1+J^9\) in the image algebra with displacement
ideal \(J\). Products and conjugation do not change
this calculation of the leading terms: in the
graded target the leading classes add and their
brackets are bilinear.

This applies to the subgroup generated by three
chosen lifts of the generators of \(E_0\).
That subgroup surjects onto \(E_0\), so its second
derived subgroup supplies lifts of all of \(E_0''\).
Their pairings are independent of the lifts because
the affine kernel is centralized by squares.
If the degree-nine component of the displacement
algebra vanishes, nilpotence gives \(J^9=0\) for
finite cubic groups, and the remaining pairing
would vanish as well. The degree-eight test only
establishes the inclusion in \(1+J^9\).

### Degree nine vanishes and excludes the full two-block family

Run the same checker with `--degree 9`. Keeping
the degree-nine terms in each of the original
cubic equations gives graded dimensions
\(1,3,9,20,31,33,24,9,3,0\).
Thus the degree-nine word space lies entirely
in the two-sided relation ideal modulo words of
degree ten. For any actual finite three-generator
cubic group action, this gives \(J^9=J^{10}\).
The group has exponent dividing four, hence is a
finite 2-group, and \(J\) is an image of its
nilpotent binary group-algebra augmentation ideal.
It follows that \(J^9=0\). Combined with the
degree-eight calculation this shows that every
finite three-generator cubic group in
characteristic two has derived length at most
three.

For an affine lift of \(E_0\), choose lifts of the
three generators of \(E_0\). The subgroup they
generate is cubic and surjects onto \(E_0\), so
its second derived subgroup surjects onto
\(E_0''\). This subgroup is metabelian by the
three-generator bound. Because the affine kernel
centralizes lifts of \(E_0''\), the internal
commutator pairing is independent of these
choices and is therefore zero in the full lift.
The mixed and split pairings were already zero.
The two-block family over \(G_0\) consequently
admits no cubic affine lift with derived length
four. The three-generator calculation does not
decide the existence question for all ranks.

### Three-generator consequences in the four-generator calculation

In the free degree-eight word space on four letters,
form the six brackets of pairs of letters, the fifteen
brackets of pairs of those, and their 105 pairwise
brackets. These last words span the possible degree-eight
third derived terms. Binary elimination in the free
word space gives rank 105.

Every three-dimensional subspace of the span of the
letters supplies degree-eight relations. Choose any
basis \(a,b,c\) of that subspace and use it in the
three-generator test. Each basis vector is the linear
part of the displacement of a product of the original
four generators. The three-generator result therefore
kills the corresponding three degree-eight third
derived brackets. The resulting relation span for
each subspace is independent of basis, since at each
of the three steps it is the span of all pairwise
brackets from the previous space.

There are fifteen three-dimensional subspaces. To
reproduce the rank, enumerate independent triples of
nonzero binary masks on four bits, keeping one triple
for each distinct seven-element span of nonzero masks.
Expand the three nested brackets for each retained
triple into words and eliminate over \(\mathbb F_2\).
The resulting rows have rank 41. Their span lies
inside the 105-dimensional space, so these consequences
leave a degree-eight image of dimension 64 for
further cubic relations to test.

For a second bound, impose the expanded cubic norms
for all positive words of lengths one through five
in four generators, truncating displacement degree
at eight. The elimination can be done by exact
letter support. Specializing each unused generator
to the identity and adding the resulting norms
isolates each support component. Multiplication by
a displacement letter moves such a component to
the support obtained by adjoining that letter.
The graded dimensions of the resulting quotient
are \(1,4,16,50,114,181,206,165,116\). Among the
105 named degree-eight brackets, 51 individually
reduce to zero. Reducing the full list and eliminating
its remainders gives image rank 14, already obtained
from the norms of length at most four. The surviving
classes require further identities or an exact cubic
realization before they decide the four-generator case.

### Short words suffice for an exact truncated cubic test

In displacement degree at most \(d\), the norms of
positive generator words of length at most \(d\)
already generate the relations for all positive
words. To see this, fix a word with \(n\) positions.
For \(S\subseteq\{1,\ldots,n\}\), let \(N(S)\)
be the norm of the subword on the positions in
\(S\). Expand \(N(S)=1+g_S+g_S^2+g_S^3\)
in the displacements. The binary sum of \(N(S)\)
over \(S\subseteq T\) keeps exactly the terms
using every position in \(T\). These terms
vanish when \(|T|>d\), since each used position
contributes a displacement in at least one of
the copies of the word. Summing these differences
over all \(T\) reconstructs the original norm.
Thus each norm is a binary sum of norms of
subwords of length at most \(d\). Within each
length only cyclic rotation representatives need
be used, since cyclically rotating a word conjugates
it by a unit.

Consequently, testing through length eight gives
an exact cubic action in the degree-eight truncated
quotient. The generated group of units is finite.
Its inverse generators are positive powers, since
each generator already has order dividing four.
If an internal test bracket survives in degree
eight of this particular quotient, it is the
leading term of a nontrivial third derived
commutator in an actual finite cubic group.

### A finite four-generator cubic group has derived length four

The run through all cyclic rotation representatives
of lengths one through eight gives graded dimensions
\(1,4,16,50,114,181,201,165,116\). The rank of the
degree-eight third derived image remains 14 when
the length-seven and length-eight norms are added.
The subword cutoff makes this an existence result.
Take the subgroup generated by \(1+X_1,\ldots,1+X_4\)
in the units of the 848-dimensional binary algebra
defined by these relations. It has a faithful cubic
action by left multiplication on that algebra.
A degree-eight third derived bracket survives, so
the third derived subgroup is nontrivial. The fourth
is trivial because \(J^9=0\) in the truncated algebra
and the derived displacement degree doubles at
each step. This gives derived length exactly four.
It settles the cubic-action example in rank four
while leaving the positive-cover question open.

For an explicit witness, put \(g_i=1+X_i\).
The checker finds
\[
  \bigl[\ [[g_1,g_2],[g_1,g_3]],\
         [[g_1,g_2],[g_3,g_4]]\ \bigr]\ne 1.
\]
The two inner entries lie in the second derived
subgroup. Its degree-eight displacement is
nonzero by reduction against the full relation
ideal. To reproduce the dimensions, rank, and
witness, compile [check_four_generator_cubic.cpp](check_four_generator_cubic.cpp)
with a C++20 compiler and run it.

```sh
c++ -std=c++20 -O3 problems/mo-428515/check_four_generator_cubic.cpp -o /tmp/check-four-generator-cubic
/tmp/check-four-generator-cubic
```

The example rules out deriving a uniform
derived-length bound of three from the
characteristic-two cubic displacement condition
alone. A bound of four or higher could still be
sufficient for a positive-cover argument. The
example itself satisfies the global equation
\(x^4=1\).

### Higher precision gives a rank test on the congruence layer

An individual cubic matrix over \(\mathbb F_2\)
always has an integral lift with quartic norm zero.
Its Jordan blocks have sizes one through three.
For a block of size \(j\), take the integral
companion matrix of \(t+1\), \(t^2+1\), or
\((t+1)(t^2+1)\), respectively. Each polynomial
divides \(1+t+t^2+t^3\), and its reduction modulo
two is \((t+1)^j\). Conjugating the direct sum by an
integral lift of the binary change of basis over
\(\mathbb Z_2\) gives the specified matrix modulo
two. Thus higher precision places no additional
restriction on a single cubic matrix. The same
passing shift across a coset of the action group
does impose a constraint.

Let \(G\le\mathrm{GL}(A)\) be the action on a
homocyclic abelian group \(A=(\mathbb Z/2^n)^m\).
Suppose \(r\) fixed shifts cover \(G\) by quartic
norms divisible by \(2^{n-q}\), where
\(q=\lfloor\log_2 r\rfloor\), as obtained above
from the shifted quartic cover. For
\(1\le k<n-q\), let \(K_k\) be the kernel of
reduction modulo \(2^k\) in \(G\), and let
\(W\subseteq\operatorname{End}(A/2A)\) be the
image of \(K_k\) under \(u\mapsto (u-I)/2^k\bmod2\).
This is an additive subspace because multiplication
in that congruence layer adds the displacements.

Fix \(g\in G\). As one varies \(gK_k\),
each shift \(s\) tests the matrices congruent to
\(T=gs\) modulo \(2^k\), with perturbations
\(2^kTX\) for \(X\in W\). Conjugating by \(s\)
permutes \(W\). A shift contributes no solutions
unless \(N(T)\equiv0\bmod 2^k\), where
\(N(T)=I+T+T^2+T^3\). Otherwise its condition
modulo \(2^{k+1}\) is affine on \(W\).
Put \(B=\bar T-I\) in characteristic two.
The linear part, up to left multiplication
by \(\bar T\), is
\[
  D_B(X)=B^2X+BXB+XB^2 .
\]
This follows by retaining one perturbation
in each power of \(T\). Terms with two
perturbations vanish modulo \(2^{k+1}\).
Reduction of a passing norm modulo two also
gives \(B^3=0\). The \(r\) affine solution
sets cover \(W\), so for some passing shift
\(\operatorname{rank}(D_B|_W)\le q\).

If \(W\) has codimension at most \(c\) in the
full endomorphism space, then
\(\operatorname{rank}D_B\le c+q\).
For \(b_j\) Jordan blocks of size \(j\) in \(B\),
the Jordan-pair ranks computed above give
\[
  \operatorname{rank}D_B
  =2b_1b_3+b_2^2+4b_2b_3+3b_3^2
  \ \ge\ \tfrac34(b_2+2b_3)^2 .
\]
Thus some shift of every element of the mod-two
action image has displacement rank at most
\(\lfloor\sqrt{4(c+q)/3}\rfloor\).
The bounded-rank diameter argument above now
bounds the exponent of the mod-two action image
in terms of \(c,r\) alone. In detail the low-rank
set \(S\) has density at least \(1/r\), the subgroup
it generates has index at most \(r\), and each
element of that subgroup is a product of at most
\(3r\) members of \(S\). Its displacement rank
is uniformly bounded, hence so is its order
by restriction to its displacement image.
A factorial power enters that subgroup, giving
an exponent bound for the whole image. With
the bounded derived length of the congruence
kernel this gives the same positive descent
as in the exterior-square case.

This criterion uses a single congruence layer of
bounded codimension. Without such a hypothesis
the derivative bound is only on \(W\), which
can be much smaller than the full endomorphism
space.

For \(k\ge2\) the spaces \(W_k\) increase under
the common identification with endomorphisms
of \(A/2A\). Squaring \(I+2^k X\) gives
\(I+2^{k+1}X\) modulo \(2^{k+2}\), since
\(2k\ge k+2\). Thus among the eligible layers
of depth at least two the last one,
\(k=n-q-1\), gives the strongest codimension
bound by this argument.

### A small space of rank-one variations can bound shifted squares

Keep the same congruence layer \(W\). Suppose
there is a nonzero \(u\in V=A/2A\) and a
subspace \(E\le V^*\) of codimension at most
\(c\) such that \(u\otimes E\subseteq W\).
No invariance of \(E\) or of the line
\(\langle u\rangle\) is needed. For a selected
shift write \(B=\bar T-I\); then \(B^3=0\) and
\(\operatorname{rank}(D_B|_W)\le q\).

Choose \(\ell\in V^*\) with
\(\ell(u)=1\) and \(\ell(Bu)=\ell(B^2u)=0\).
This is possible since \(u\notin\operatorname{span}
\{Bu,B^2u\}\): a relation to the contrary
would give \((I-aB-bB^2)u=0\), with the
operator invertible by nilpotence. Now
\[
  \ell\circ D_B(u\otimes\phi)=\phi B^2
  \qquad(\phi\in E).
\]
Consequently \(\operatorname{rank}B^2\le q+c\).
The dual condition, that \(E'\otimes\phi\)
lies in \(W\) for one nonzero \(\phi\) and a
codimension-\(c\) subspace \(E'\le V\), gives
the same bound by transposition.

Every element of the mod-two action has a shifted
choice with square displacement rank at most
\(q+c\). Thus \(r\) translates of the set of
elements with that square rank bound cover the image. In a finite 2-group image this set has
density at least \(1/r\). The invariant-flag
bound for dense bounded-square-rank sets gives
a derived-length bound for the image. Together
with the congruence-kernel bound it gives positive
descent under the same faithfulness assumptions
as above. This criterion applies even when the
congruence layer has unbounded codimension in
the full endomorphism space.

### An actual scalar subgroup can force a shifted involution

Suppose instead the action group contains a scalar
subgroup \(Z\), with more than \(r\) distinct entries
modulo \(2^{n-q}\). Set \(P=n-q\) and assume
\(P\ge1\). On a coset \(gZ\) each shift \(s\)
leads to matrices \(uT\), where \(T=gs\) and
\(u\) is a scalar entry of \(Z\). For any two of
these entries,
\[
 N(uT)-N(vT)
 =(u-v)\bigl(T+(u+v)T^2+(u^2+uv+v^2)T^3\bigr).
\]
Scalar units \(u,v\) are odd. The parenthesized
matrix reduces to \(\bar T+\bar T^3\).
If \(\bar T^2\ne I\), this matrix has an odd
entry since \(\bar T\) is invertible. Therefore
two passing entries for this shift must agree
modulo \(2^P\). Such a shift can cover at most
one scalar residue. Since there are more than
\(r\) residues, some passing shift has
\(\bar T^2=I\).

This holds for every \(g\), so the mod-two
action image is covered by the \(r\) translates
of its involutions and identity. The bounded
derived radical from the inversion theorem,
followed by the congruence-kernel argument,
gives positive descent. This uses actual scalar
elements at several congruence levels, rather
than a dimension bound on any single layer.

### A central congruence element can replace the scalar subgroup

The same argument applies to a central subgroup
of congruence elements. Suppose \(Z\) has more
than \(r\) distinct matrices modulo \(2^P\), with
\(P=n-q\) as above. Assume that for any two
distinct residues \(U,V\) in \(Z\), the first
nonzero binary coefficient of \(U-V\) has
corank at most \(c\). All matrices of \(Z\)
reduce to \(I\) modulo two. Since \(U,V,T\)
commute, the norm difference factors as
\[
 N(TU)-N(TV)
 =(U-V)\bigl(T+T^2(U+V)+T^3(U^2+UV+V^2)\bigr).
\]
If both matrices pass the same shift, divide by
the first nonzero power of two in \(U-V\) and
reduce modulo two. The result is \(D(\bar T+\bar
T^3)=0\), where \(D\) is the binary coefficient
of \(U-V\) at that power. Hence
\(\operatorname{rank}(\bar T^2-I)\le c\).
A shift whose square displacement rank exceeds
\(c\) can cover at most one residue in each
coset of \(Z\). Since there are more than \(r\)
residues, some passing shift has square rank
at most \(c\). As before, in a finite 2-group
image this gives the bounded derived-length
conclusion by the invariant-flag argument.

In particular, take a central element \(U=I+2^kX\)
with \(k\ge2\) and nonzero \(\bar X\) of corank
at most \(c\). Squaring raises the first
nonzero displacement degree by one and leaves
its leading coefficient \(\bar X\) unchanged.
Odd powers also preserve the leading coefficient.
For any distinct powers of \(U\) modulo \(2^P\),
their difference therefore has leading coefficient
\(\bar X\), since multiplying by a power of \(U\)
has no effect modulo two. If \(P>k\) and
\(2^{P-k}>r\), the cyclic group generated by \(U\)
meets the criterion. This case allows a nonscalar
\(X\) and requires only one central direction.

Centrality of \(U\) itself can be dropped if the
leading coefficient is nearly central in the
mod-two action. Suppose \(U=I+2^kX\in G\)
with \(k\ge2\), and \(\bar X\) has corank
at most \(c\). Assume that the rank of
\([\bar h,\bar X]\) is at most \(b\) for every
\(\bar h\) in the mod-two action image, with
the bracket here the additive matrix commutator.
Again require \(2^{P-k}>r\).

For a fixed shift \(s\), two passing elements
of the form \(gU^a s\) with distinct residues
of \(U^a\) modulo \(2^P\) differ first at a
depth \(j<P\). Their difference at that depth
is \(\bar T Y\), with \(\bar T=\overline{gs}\)
and \(Y=\bar s^{-1}\bar X\bar s\), by the
calculation of cyclic powers above. Subtract
the norms modulo \(2^{j+1}\) and use the
linearization at that layer to get
\(D_B(Y)=0\), with \(B=\bar T-I\).
The identity
\[
  D_B(Y)=B^2Y+[B,Y]B
\]
then gives \(\operatorname{rank} B^2\le c+b\),
since \(Y\) has corank at most \(c\) and its
commutator with \(B\) has rank at most \(b\).
The pigeonhole argument on the cyclic residues
again gives a passing shift with bounded square
rank. In particular it is enough for the
leading coefficient \(\bar X\) to centralize
the action modulo two, even if \(U\) fails
to centralize the action at higher precision.

### The cover bounds simultaneous centralizers in deep congruence layers

Work in the action image modulo \(2^P\), with
\(P=n-q\) as above, and let \(s_1,\ldots,s_r\)
be the shifts. For any \(g\) in this image,
let \(C_g\) be the common centralizer of
\(gs_1,\ldots,gs_r\) among action elements
congruent to \(I\) modulo four. If \(P\ge4\),
then the image of \(C_g\) modulo \(2^{P-2}\)
has order at most \(r\).

Indeed the cover applies to each \(ug\) with
\(u\in C_g\). For any passing shift \(s_i\),
multiplying the zero norm by \(ugs_i-I\)
gives \((ugs_i)^4=I\) modulo \(2^P\).
The factors \(u\) and \(gs_i\) commute, so
\(u^4=(gs_i)^{-4}\). Each shift thus permits
at most one fourth-power value. Fourth powers
separate the input residues modulo \(2^{P-2}\)
in the subgroup congruent to \(I\) modulo
four. In fact for such matrices \(U,V\),
writing \(D=U-V\) gives
\[
  U^2-V^2=2D+(U-I)D+D(V-I).
\]
If \(D\) first appears at degree \(j\), the
first term appears at degree \(j+1\) and the
others at no earlier than \(j+2\). Apply this
twice. This gives the separation even for
pairs \(U,V\) that do not commute with each
other.

In particular, at every depth \(2\le k\le P-3\)
the binary layer of actual simultaneous
centralizing elements has dimension at most
\(q\). This concerns directions that lift to
commuting elements modulo \(2^P\), since a
binary common fixed vector need not admit
such a lift.

### A stronger precision bound for invertible differences

For central congruence elements \(U,V\equiv I\bmod4\)
whose first nonzero difference coefficient is
invertible modulo two, the zero norm improves the
separation by one bit. Assume \(P\ge3\), and
suppose both pass a shift \(T\). The norm difference
factors as above. Its second factor reduces
modulo four to
\(T(I+2T+3T^2)\).
This matrix is nonzero modulo four for a
passing shift. Indeed \(T^4=I\bmod8\), since
\((TU)^4=I\bmod8\) and \(U^4=I\bmod8\).
If \(I+2T+3T^2\equiv0\bmod4\), then
\(T^2\equiv I+2T\bmod4\). Squaring this last
equation modulo eight gives
\(T^4\equiv I+4(T+I)\bmod8\), so
\(T\equiv I\bmod2\). But that implies
\(T^2\equiv I\bmod4\), contradicting
\(T^2\equiv I+2T\bmod4\).
The bracket in the norm difference therefore
has a nonzero entry modulo four. After dividing
\(U-V\) by its leading power of two, multiplying
by its invertible coefficient cannot increase
the valuation. Thus if both pass, \(U,V\) agree
modulo \(2^{P-1}\).

A subgroup of central congruence elements whose
distinct residues have invertible leading
differences therefore has at most \(r\)
residues modulo \(2^{P-1}\). For a central
cyclic direction \(I+2^kX\), with \(k\ge2\)
and \(\bar X\) invertible, this gives
\(2^{P-1-k}\le r\) when \(P>k\).
This also applies to scalar congruence directions.

Two consequences separate the role of actual scalars
from their binary leading coefficients. If the full
binary layer \(W_k\) occurs for some \(k\ge2\), then
squaring gives full layers at all greater depths.
Successively correcting each coefficient shows that
the action group contains the full congruence
subgroup at depth \(k\), including all scalars
congruent to \(1\bmod 2^k\). The scalar count just
proved forces \(2^{P-1-k}\le r\) when \(P>k\),
so a full layer cannot occur below depth
\(P-1-q\).

In contrast, a layer that merely contains the
binary identity \(I\) supplies one element
\(I+2^kX\) with \(\bar X=I\), without giving
actual scalars. The preceding mod-two commutator
test applies with \(c=b=0\). When \(k\ge2\)
and \(2^{P-k}>r\), this alone forces a passing
shift that is involutory modulo two for every
action element.

### A layer of bounded codimension supplies an almost scalar direction

Let $W_k$ be the space of binary leading coefficients
of the action elements congruent to $I$ modulo $2^k$.
Suppose $k\ge2$, $2^{P-k}>r$, and the action
dimension $d$ exceeds the codimension $c$ of
$W_k$ in $M_d(\mathbb F_2)$. Then for each
action element one of the passing shifts has square
displacement rank at most $3c$.

The cosets of the matrix units span $M_d/W_k$.
Choose $c$ of those cosets as a basis and express
$I+W_k$ in that basis. The corresponding sum $E$
of at most $c$ matrix units has rank at most $c$,
and $X=I+E$ lies in $W_k$. Thus $X$ has
corank at most $c$, so it is nonzero. Moreover for
every binary action matrix $A$,
$$
  \operatorname{rank}[A,X]
   =\operatorname{rank}(AE-EA)\le 2c.
$$
Use any lift of $X$ at depth $k$ in the cyclic
residue argument above. This gives the stated $3c$
bound. More generally the same proof uses the rank
distance from $I$ to $W_k$ in place of its
codimension, provided the distance is smaller
than $d$. When $d\le c$, any passing shift
already has square displacement rank at most $c$.

Consequently, a uniform codimension bound at a depth
with more than $r$ cyclic residues suffices for
the bounded derived-length step. The earlier centralizer
estimate bounds the dimension of directions that
lift to simultaneous commuting elements. An estimate
of the rank distance to $I$ in the entire layer
requires a further argument.
