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

Next, use one detected relator and a finite simple quotient to show
that the target band is clopen. Then build a local copy of each cylinder
in a finite subdivision and repeat inside shrinking neighborhoods.
The [candidate notes](../../CANDIDATES.md) record the explicit matrix
route for the required finite simple quotients.
