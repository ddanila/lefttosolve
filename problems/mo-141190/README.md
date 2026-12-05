# MO 141190 R1.H2

The [merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/194237)
asks for disjoint clopen copies of a set that avoids the free marking,
inside any clopen neighborhood of that marking. The copies may
accumulate only at the free marking.

[Cylinder.lean](Cylinder.lean) checks the first part of the construction.
For a quotient homomorphism f and a normal subgroup R that maps onto
the quotient, intersecting with ker f gives a homeomorphism from the
markings containing R to those between R ∩ ker f and ker f. The inverse
adjoins R, and a fixed lift of the image of each tested word makes the
inverse continuous. A normal subgroup of a direct product that omits an
element of a centerless simple factor lies in the other factor. Markings
containing the normal closure of a finite set form a clopen cylinder.

The helper file compiled under Lean 4.33.1 with pinned Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474` and statement blob
`43f043376525cb353c0965782bb5bfbe5051e372`. The reduction dependency
was reconstructed from the merged PR diff, blob
`56a7af2faa6c50bf69ca6543b99c4762d1287db8`, and compiled locally.

For a fixed finite quotient, the multiplication table for chosen lifts
and their conjugation relations give a finite normal generating set for
the intersection of the kernel with the normal closure of a relator.
The upper condition on the image band is tested by excluding one lift
of a nonidentity quotient element. Together these give a checked
clopen copy of each relator cylinder inside any prescribed
finite-coordinate neighborhood detected by that quotient. The kernel
intersection is injective on the whole collection of normal subgroups
that surject to the same centerless simple quotient. A checked finite
cover lemma selects finitely many relators that detect a compact set of
markings away from the free marking.

Lean now checks that one quotient detecting the entire cover and the
forbidden words gives a clopen copy of the whole set. Every marking in
the copy contains a nonidentity word. Take any detecting relator in
the original marking and raise it to the order of the finite quotient.
This puts it in the kernel, and torsion-freeness keeps it nonidentity.
A checked neighborhood lemma reduces any neighborhood of the free
marking to finitely many forbidden words. Together these yield one
clopen copy inside any such neighborhood, conditional on the existence
of simultaneously detecting finite centerless simple quotients.

An enumeration of the free group now gives a checked decreasing
sequence of clopen neighborhoods whose intersection is the free
marking. Lean also checks that the remainder after removing the free
marking and any family of copies subordinate to that sequence is open.
At any point of the remainder, one neighborhood in the sequence
excludes the point and contains the entire tail of the family. The
finite prefix can then be removed by clopenness.

Strong recursion now chooses each new copy inside its neighborhood
minus the finite union of earlier copies. Lean checks the resulting
partition in the subtype of the original clopen neighborhood, including
the homeomorphisms from the copied set. This proves the exact reduction
H2 conditional on the separating quotient supply.

[Transvections.lean](Transvections.lean) checks that the upper and lower
integer transvections with parameter 2 freely generate a subgroup.
A nonzero power of either sends the other coordinate's strict
absolute-value cone into its own. The free-product ping-pong lemma
then gives injectivity. A scalar determinant-one matrix in dimension
two squares to the identity, so torsion-freeness shows that every
nonidentity word has a nonscalar image.

Lean checks that a single sufficiently large prime preserves
nonscalarity on a finite set of matrices. The prime exceeds the
absolute values of all off-diagonal entries and diagonal differences,
so reduction cannot erase a nonzero one. Lean also checks that a
homomorphism into SL₂ over a prime field is surjective if its image
contains opposite transvections with nonzero coefficients. Integer
powers generate all coefficients in each direction.

Next, pass to the projective quotient and assemble the rank-two
separating quotients, then extend the construction to higher ranks.
The [candidate notes](../../CANDIDATES.md) record the matrix route.
