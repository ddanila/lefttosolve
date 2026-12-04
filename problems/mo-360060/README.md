# MO 360060

The [complete disproof](../../proofs/mo-360060.lean) passed the official checker. Proof Git blob `a255ec0353ee424f985ffb2e9bbb4c903fcf674d`, tools tree `85343105`. The kernel audit reported `propext`, `Classical.choice`, and `Quot.sound`.

The cached statement blob is `16570266280cf71fd7401cdaf4969500880317a4`. Its exact proof path had no site receipt, its desk team was empty, the all-state PR search found only closed #151902, and none of the five settlement registries matched. Refresh the upstream statement, checker and competition before filing. The source presents the two implications as open questions. [MathOverflow](https://mathoverflow.net/questions/360060/existence-of-nontrivial-transfinite-divisibility-in-r-modules)

Use the product of matrix rings over `𝔽₂`, with one factor of each positive size. A sequence of nilpotent shifts witnesses infinite regular rank, since each pair of successive finite images differs in a sufficiently large factor.

For arbitrary s, choose in each factor a generalized inverse t of right multiplication on row vectors that lifts the image at stage n+1 to stage n. To construct it, take a basis of the stable image and successively extend it to bases of the earlier images. Lift each new basis vector from the image one stage earlier, and extend the resulting map by zero along a complement of the first image. Assembling the coordinate maps gives `s*t*s=s` and `s^(n+1)*t=uₙ*s^n`. The latter equality follows by choosing a preimage on each basis vector in each finite factor. For any right module, if y is in every finite image then y*t is also in every finite image, and `(y*t)*s=y`. Thus the chain stabilizes at ω. This contradicts unbounded ranks for every s and disproves the first implication, which suffices for the conjunction.

An exhaustive enumeration of all 530 endomorphisms of the vector spaces of dimensions one through three over `𝔽₂` found a generalized inverse preserving the required image filtration in every case. The finite-dimensional complement and section machinery is available in pinned Mathlib.

[FilteredSection.lean](FilteredSection.lean) checks the finite-factor construction. A linear section on the stabilized image is extended backwards by projecting onto the next image and using a fresh section on the complement. The resulting section gives both endomorphism identities. The product construction uses the opposite of the product of endomorphism rings so that right multiplication acts in row-vector order. The shift in dimension n+1 has nonzero nth power and zero next power.
