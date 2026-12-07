# MO 370559

The conjecture asks whether derived equivalence to a finite-dimensional hereditary algebra is independent of the field for a quiver presentation with coefficients in `{±1}`. Use one vertex with two loops `a` and `b`, and the two relations `a-b` and `a+b`. Over `𝔽₃` both loops vanish, so the algebra is the field. Over `𝔽₂` the loops coincide. The surviving loop is central and maps to the indeterminate in `𝔽₂(t)`. [MathOverflow question](https://mathoverflow.net/questions/370559/algebras-derived-equivalent-to-a-hereditary-algebra)

## Screening evidence

- The exact statement snapshot has Git blob `2b71df56b70618abea6f8326727b4de5c344d824`. Its existential target is finite-dimensional, and the presented algebra can be infinite-dimensional. Recheck the live statement and checker before filing. The most recent contents request returned 429. The checker baseline is tools tree `0ee4a3c9483cf7e5452c77f1ecc4f3f74cd02392`.
- At upstream commit `d658038fd36ff3f36fe6e70d7518ede8d2c2a7df`, the exact proof path was absent. The all-state competition search found only merged statement [#151856](https://github.com/lefttosolve2/open-math-agents/pull/151856). The site check found no receipt for the exact path. Refresh both checks before filing.
- The five settlement registries had no match for the ID or source URL at settlement tree `676e2701765d63e359991afc88a8897ea02f2b3a`. The optional community reports blob was unavailable during throttling.
- Local Mathlib has fully faithful derived stalk functors and the localization API for natural transformations. The search did not find the compact-to-perfect theorem needed for the initial approach.
- Exact modular row reduction through degree eight gave dimension one in every tested degree over `𝔽₂`, and zero in positive degrees over `𝔽₃` and `𝔽₅`. Degree zero had dimension one in all three characteristics.
- A single-file route uses the natural endomorphism defined by the surviving loop and the following detection property.

## Derived category argument

For a finite ring, every nonzero derived object receives a nonzero map from a regular-module stalk in some degree. A nonzero homology class lifts to a cycle and determines a chain map from that stalk. Applying homology detects the map after localization. Full faithfulness of the stalk functor gives a finite endomorphism set for its source because regular-module endomorphisms are determined by the image of one.

On the characteristic-two side, use the fraction-field module as a stalk. Multiplication by the central loop descends to a natural endomorphism of the identity on the derived category. Any two distinct powers give an invertible difference on the fraction-field stalk. On an object with a finite endomorphism set some two powers coincide. Naturality and cancellation then force every map from that object into the fraction-field stalk to vanish. An ordinary categorical equivalence preserves zero morphisms and finite endomorphism sets, so the detection property excludes every finite-dimensional target over `𝔽₂`.

## Checker and filing

[FiniteEnd.lean](FiniteEnd.lean) checks the derived obstruction for a central element whose image in a field has distinct powers. [Presentation.lean](Presentation.lean) contains the checked counterexample at every base universe with the standard localization hom universe. The published Lean statement leaves four localization hom universes independent. The unannotated `type_of%` signature required by the submission checker retains those independent universe parameters, and Lean rejected the specialization at that signature.

[StatementCorrection.lean](StatementCorrection.lean) fixes the four localization hom universes to `u + 1`, the level chosen by `HasDerivedCategory.standard` for `ModuleCat.{u}`. The checker accepted the corrected statement, Git blob `ebcf00eb029dee9d16ee21569ca5531867fedb64`, and the corresponding disproof, Git blob `30c45bd38b64a954b43860461de3561035cc1ca9`, using tools tree `0ee4a3c9483cf7e5452c77f1ecc4f3f74cd02392`. Its statement verdict calls for human translation review. The proof audit reported `propext`, `Classical.choice`, and `Quot.sound`.

The proof artifact starts with `import OMAStatements.S_mo_370559` and a blank line. Append both Lean files in the order above, dropping their imports and changing the five-level specialization of `main` in `Presentation.lean` to `main.{u}`. Finish with a blank line and `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370559.main) := MO370559.registered_disproof`.

The latest main check reached commit `f6cf29a10cce9dc7c0bd891bb0970a185d913c3c` and confirmed the checker tree. The exact statement and proof path reads returned 429 or 502. The all-state PR search still showed only the original statement, and the site reported no pending proof receipt. Retry the exact-path check before filing the correction, and wait for the corrected statement to land before filing the disproof.

The live tools tree still matches the checked version. The batch queue rejects modifications under `statements/` and rejects a statement path already on `main`. Route the checked correction through maintainers before filing the disproof. [Upstream batch checker](https://github.com/lefttosolve2/open-math-agents/blob/4edb82ec75e3d637469ca64c429a4b270689dce3/tools/batch_check.sh)

## Why the localization universe matters

At 18:25 UTC the original statement was still upstream at the same
blob, and both the exact proof path and proof receipt were absent.
Its four localization hom universes are independently quantified
in the checked theorem signature. A standard derived localization
exists in the maximum of the object and hom universes. In contrast,
there cannot be a choice of derived category with strictly smaller
hom universe for the module category of a nonzero ring in this
setting.

For example, take modules in universe $u=v+1$ and suppose a
localization with homs in universe $v$ is chosen. Over a nonzero ring,
the degree-zero stalk functor is fully faithful on modules. Take the
regular module and the free module on the index type $\mathrm{Type}_v$.
A map from the regular module is determined by the image of 1, and
the free basis gives an injection of $\mathrm{Type}_v$ into the
underlying set of such maps. Full faithfulness would then give an
injection from $\mathrm{Type}_v$ into a derived hom type in universe
$v$, contradicting the non-smallness of $\mathrm{Type}_v$ there.
Consequently the finite-field counterexample cannot be instantiated
at that choice of hom universe. This explains why porting the
checked proof at the standard universes is not just a matter of
adding more universe parameters. The correction fixes those
universes at the levels where the counterexample is defined.

In fact the exact statement has a true low-universe specialization.
Take object universe $u=v+1$ and all four localization hom universes
equal to $v$. Whenever the two required source localizations are
given, the preceding argument forces both presented rings to be zero
rings. On each side choose the presented ring itself as the target.
It is finite-dimensional, all its modules are zero and hence
projective, and the given localization supplies the reflexive
equivalence. Both existential claims therefore hold. This is a
mathematical obstruction to a disproof uniform in the four universe
parameters. [SmallUniverse.lean](SmallUniverse.lean) kernel-checks
this specialization against the exact upstream statement on Lean
4.33.1. The axiom audit for `MO370559Small.low_claim` reports
`propext`, `Classical.choice` and `Quot.sound`, with no dependency
on the statement's placeholder proof.
