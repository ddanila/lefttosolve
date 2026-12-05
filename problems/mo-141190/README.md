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

Lean checks that reduction followed by quotienting by the center gives
a finite centerless simple quotient detecting the entire finite set of
words. The selected prime exceeds 3, so 2 and its square minus 1 are
nonzero. This gives perfectness of the special linear group and
simplicity of the projective quotient. Applied to the two integer
transvections, the construction establishes separation in rank two.

For rank d+1, [FreeEmbedding.lean](FreeEmbedding.lean) embeds the free
group into the rank-two group on a and b using a^d and the conjugates a^(-i) b a^i for
0 ≤ i < d. The proof uses an action on pairs consisting of a state in Fin d and
a word in the larger free group. The generator a advances the state
and multiplies the word by the extra generator at wraparound. The
generator b keeps the state and multiplies by the generator for that
state. Starting at state zero, each proposed image acts by multiplying
by the corresponding generator and returns to zero. The image
contains b and a^d, as required for transvection surjectivity.

The [assembled H2 proof](../../proofs/mo-141190.R1.H2.lean) compiles
against the exact merged reduction. The stock checker accepted it with
the checker and catalog from upstream `1b0823e0fe`. Its axiom audit reports only
`propext`, `Classical.choice` and `Quot.sound`. The proof Git blob is
`c46708dc8db818836740192b801ca881a4c08991`.

The signed queue returned [receipt 42741](https://lefttosolve.com/r/42741)
at 14:50 UTC on 5 December. The live queued receipt matches the account,
path, Git blob and SHA-256 digest. The independent H1 remains a separate
prerequisite for resolving the root problem.

## H1 and restriction along the rank embedding

The rank embedding used for H2 cannot give H1 by restricting ambient
normal subgroups to the embedded group. Two distinct generators of the
higher-rank group are conjugate in the ambient rank-two group, so their
images in every restricted quotient have equal orders.

Lean checks that for any finite quotient of the higher-rank group,
there is a normal subgroup inside its kernel that cannot arise by this
restriction. Refine the chosen quotient using a homomorphism to the
infinite cyclic group that kills the first of those generators and
sends the second to a generator. Raising both to the order of the
finite quotient puts the first power in the refined kernel and keeps
the second out. The simultaneous separation result used for H2 supplies
the initial finite quotient for any finite list of forbidden words.
Thus the obstruction persists in every neighborhood of the free
marking for rank at least three.
