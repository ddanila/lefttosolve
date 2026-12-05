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

An FC subgroup need not have a commutator subgroup of bounded exponent.
For example, the restricted direct sum of dihedral groups of orders 2p
over the odd primes is an FC group, since each element has finite support,
but the rotation subgroups of prime order lie in its commutator subgroup.
In a finite extension, the ambient coefficients can also have infinite
conjugacy classes, as reflections do in the infinite dihedral group.
The unrestricted virtually FC case remains open in this screen.
