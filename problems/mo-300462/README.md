# MO 300462

The upper bound in statement blob `80fe7c14132192cc1c93d357e72448f36106d366` fails for the path algebra of the line `0 → 1 → 2 → 3 → 4 → 5 → 6` over an algebraically closed field, modulo the three paths from 0 to 3, 2 to 4, and 3 to 6. The answer on the source post gives a different example that only disproves equality. [Source](https://mathoverflow.net/questions/300462/on-the-injective-dimension-of-a-as-a-bimodule)

## Indecomposable modules

Take the convention that `Aeᵢ` consists of paths starting at i. The projective lengths are `L = (3,3,2,3,3,2,1)`. Reading the opposite quiver in reverse order gives the same lengths. The indecomposable finite left modules are the surviving intervals. The interval beginning at i with length k has projective cover `Aeᵢ`, and its syzygy begins at i+k and has length `Lᵢ−k). Dualizing the interval and reversing the vertex order gives the injective-dimension computation. The table gives (projective dimension, injective dimension) in increasing interval-length order.

| Start | Dimensions |
| --- | --- |
| 0 | (4,0), (4,0), (0,0) |
| 1 | (1,1), (3,1), (0,0) |
| 2 | (3,1), (0,2) |
| 3 | (2,2), (2,0), (0,0) |
| 4 | (1,3), (1,3), (0,0) |
| 5 | (1,1), (0,4) |
| 6 | (0,4) |

Duality interchanges the dimensions and gives the same maximum, four, for finite indecomposable right modules. The simple-module projective dimensions are at most four. The finite radical filtration extends that bound to arbitrary modules, since each semisimple layer is a direct sum of simples. The Ext-quiver is the original acyclic line.

## A nonzero bimodule Ext class

With the upper-triangular path convention, resolve the right simple at 0 and the left simple at 6. Their projective index lists, starting in degree zero, are respectively `[0,1,3,4,6]` and `[6,5,3,2,0]`. Tensor the resolutions over the field with the left-module factor first. This resolves the tensor of the two simples over the enveloping algebra. Index a bidegree (p,q) by the right resolution degree p and the left resolution degree q. After applying Hom into the regular bimodule, its summand is the space of surviving paths starting at the left resolution vertex and ending at the right resolution vertex.

In degree four the nonzero summands are (0,4), (2,2), and (4,0). In degree five they are (1,4), (2,3), (3,2), and (4,1), in that order. Degree six is zero. In path bases the degree-four differential has columns `(1,0,0,0)`, `(0,1,1,0)`, and `(0,0,0,1)` with the usual tensor signs. Its rank is three over every field, so Ext⁵ has dimension one for this simple tensor. Thus the injective dimension of the regular bimodule is at least five.

The screen reproduced the source example's pair (4,5), then found the present pair (5,4) by enumerating the connected linear Kupisch series through seven vertices. The rank checks agreed in characteristics 2, 3 and 101. The displayed matrix and interval recurrences give a field-independent certificate. Lean formalization still requires the interval classification and the resolution calculations.

## Lean construction

[Algebra.lean](Algebra.lean) checks a finite-dimensional algebra model as a quotient of upper triangular matrices. The two-sided ideal consists of matrices vanishing on the allowed paths. Closure follows because every subpath of an allowed path is allowed. The matrix-unit images concatenate when endpoints match, vanish when endpoints differ, and are nonzero exactly for allowed paths.

For the interval classification, use the vertex-idempotent grading of a right module and let T act by the sum of the arrows, so T raises degree by one and is nilpotent. Choose a homogeneous vector v in a longest chain of length ℓ. A linear functional λ supported in its final degree with λ(T^(ℓ−1)v)=1 gives the projection
`x ↦ ∑ⱼ λ(T^(ℓ−1−j)x) T^j v`, summed for 0 ≤ j < ℓ.
It preserves the grading, is the identity on the chain, and commutes with T by shifting the sum and using T^ℓ=0. Thus the chain is a module summand, and induction on dimension splits the remaining module into intervals.

[Arrow.lean](Arrow.lean) checks that the nth power of the sum of the arrows is represented by the nth matrix superdiagonal. Its cube vanishes. Sandwiching a power between two vertex idempotents isolates the corresponding path and shows that a homogeneous vector shifts by exactly n grades when its image is nonzero. A linear map that intertwines the vertex projections and the arrow action therefore intertwines the full algebra action.

[ChainProjection.lean](ChainProjection.lean) checks the linear projection formula for a nilpotent operator. The projection commutes with the operator, fixes all vectors in the selected chain, is idempotent, and has range precisely the linear span of that chain. The next step is to choose the top-coordinate functional from one vertex grade and show that this projection commutes with every vertex idempotent.

[GradedProjection.lean](GradedProjection.lean) checks that every nonzero module has a longest homogeneous arrow chain, and that projection onto such a chain is linear over the full opposite algebra. Its image is the chain span. Thus the remaining classification step is to identify that nonzero summand with the corresponding interval and apply indecomposability.

[IntervalClassification.lean](IntervalClassification.lean) checks that the chain projection has full range on an indecomposable module. The chain vectors are linearly independent because they are nonzero and lie in distinct vertex grades. The resulting basis is indexed by the vertices of a surviving interval, with the vertex projections picking out its individual basis vectors and the arrow operator shifting each vector to its successor until the chain ends.

[VertexProjective.lean](VertexProjective.lean) checks that the vertex projective splits from the regular module. Evaluation on the first vector of a homogeneous chain maps the vertex projective onto the module spanned by the chain. For a full interval basis this gives the first projective surjection. The next step is to identify its kernel with the tail interval and iterate.

[PathCoordinates.lean](PathCoordinates.lean) checks a path basis for every vertex projective. [IntervalKernel.lean](IntervalKernel.lean) checks that the kernel of evaluation on an interval is exactly the span of the paths beyond its last vertex. Shorter paths cannot cancel after evaluation because their nonzero images occupy distinct vertex grades.

[TailProjective.lean](TailProjective.lean) checks that the evaluation kernel is zero for a full interval and otherwise is the image of the projective at the first omitted vertex. The map is evaluation on the first omitted path. Every longer surviving path factors through that path, so the resulting map onto the kernel is surjective.

[PathShift.lean](PathShift.lean) checks that the nth arrow power sends a path to the path extended by n vertices, or to zero once it passes the last surviving endpoint. [TailChain.lean](TailChain.lean) uses this action to check the full interval data on the evaluation kernel. If the original interval starts at i and has last arrow power l, the nonzero kernel starts at i+l+1 and has length Lᵢ−(l+1). Its top arrow power is nonzero, the next power vanishes on the whole kernel, and its chain spans the kernel. These are the hypotheses needed to apply the same projective step again.

[IntervalDimension.lean](IntervalDimension.lean) checks that the finite interval recurrence bounds the projective dimension. If the interval fills its vertex projective, evaluation is an isomorphism. Otherwise the short exact sequence shifts the bound by one and the tail starts at a strictly larger vertex. Lean also checked that each computed bound is at most four and that adding the bound of its reflected interval still gives at most four. The latter calculation will give the projective-plus-injective bound once the duality step is formalized.

[Reflection.lean](Reflection.lean) checks that transposing and reversing the vertex order defines an algebra equivalence with the opposite algebra. The map reverses each vertex idempotent and fixes the sum of the arrows, as required for the reflected action on a vector-space dual.

[ReflectedDual.lean](ReflectedDual.lean) checks the action on the vector-space dual obtained by precomposition with reflected scalars. A vertex acts through the reversed vertex, and the arrow operator acts by transposition. The construction sends surjections to injections and injections to surjections. Evaluation identifies a finite-dimensional module with its reflected double dual by an algebra-linear equivalence.

[DualInjective.lean](DualInjective.lean) checks that the reflected dual of the regular module is injective. Evaluation at the unit turns a map into it into a field-linear functional. Extending that functional along a monomorphism and then using the reflected scalar action gives an algebra-linear extension. The duals of vertex projectives inherit injectivity as retracts of this module.

[DualExact.lean](DualExact.lean) checks that the reflected dual of the short exact evaluation sequence is short exact in reverse order. [IntervalDualDimension.lean](IntervalDualDimension.lean) uses these dual sequences and the injective vertex duals to bound the injective dimension of a reflected dual by the same recurrence that bounds the interval's projective dimension.

[ReflectedInterval.lean](ReflectedInterval.lean) checks that the dual basis in reverse order gives the reflected interval chain. [DimensionSum.lean](DimensionSum.lean) combines the interval classification, the two resolution bounds, and the double-dual equivalence to prove that the exact supremum in the registered statement is at most four for this algebra.

[SimpleSupport.lean](SimpleSupport.lean) checks that a simple right module is supported at a single vertex and the arrow sum acts by zero. Its terminal basis vector generates the module, and the evaluation of every path of positive length vanishes on that generator. Reflection gives the corresponding result for left simple modules.
The same file checks that maps from a vertex projective to a module supported at a different vertex vanish.

[SimpleSyzygy.lean](SimpleSyzygy.lean) checks that the evaluation from a simple module's vertex projective is surjective and that its kernel is zero or a quotient of the next vertex projective. [ResolutionStart.lean](ResolutionStart.lean) extends two prescribed projective terms and an exact augmentation to a resolution. [SimpleResolution.lean](SimpleResolution.lean) applies that construction to the simple module.

[ExtQuiver.lean](ExtQuiver.lean) transfers the resolutions through reflection and uses `ProjectiveResolution.isoExt` to show that nonzero Ext¹ forces a strict increase in the reflected vertex rank. A maximal rank in any proposed finite cycle yields a contradiction, proving the exact acyclicity hypothesis in the registered statement.

[VertexFiltration.lean](VertexFiltration.lean) checks that the vectors with zero components below each vertex form a right submodule, with a quotient supported at that vertex. This filtration works for modules of arbitrary dimension. [FiltrationDimension.lean](FiltrationDimension.lean) transfers a uniform bound on the layer projective dimensions to the entire module. [DirectSumDimension.lean](DirectSumDimension.lean) checks that an arbitrary direct sum of modules with a uniform projective-dimension bound inherits the bound. [VertexCharacter.lean](VertexCharacter.lean) checks that the algebra acts on any single-vertex module through the corresponding diagonal character. [LayerDimension.lean](LayerDimension.lean) uses a field basis to identify such a module with a direct sum of one-dimensional modules and applies the interval bound. [GlobalDimension.lean](GlobalDimension.lean) combines the layers and transports the bound across reflection. Lean checks projective dimension at most four for every left module, as required by the registered finite global-dimension hypothesis.

[BimoduleProjective.lean](BimoduleProjective.lean) constructs projective summands over the enveloping algebra by right multiplication with the tensor of two vertex idempotents. Every map out of such a summand is determined by the image of its idempotent generator. In [BimoduleCorners.lean](BimoduleCorners.lean), this identifies the possible images in the regular bimodule with the single path between the given vertices, or zero if it is forbidden. [BimodulePaths.lean](BimodulePaths.lean) checks that the elementary map between projective summands is given by a pair of paths and that evaluating a path-valued map on this pair concatenates the paths.

[BimoduleExtDegrees.lean](BimoduleExtDegrees.lean) verifies the corner lists in degrees four through six and checks that the proposed degree-five coordinate vector lies outside the range of the displayed coboundary over every field. [InjectiveDimensionWitness.lean](InjectiveDimensionWitness.lean) turns a cocycle outside that range in an actual projective resolution into an injective-dimension lower bound. The resolution and the identification of its differential with the displayed matrix still need to be checked.

[AlgebraPathBasis.lean](AlgebraPathBasis.lean) checks that the surviving paths give a field basis of the algebra. [BimodulePathBasis.lean](BimodulePathBasis.lean) tensors those bases and projects onto each idempotent summand to give a basis of path pairs. [BimodulePathDifferential.lean](BimodulePathDifferential.lean) verifies that an elementary map concatenates each basis pair or sends it to zero if an extended path is forbidden.

[ResolutionEndpointSupport.lean](ResolutionEndpointSupport.lean) checks the finite endpoint tables. An endpoint gives a single degree-zero term at the augmented vertex, and otherwise two adjacent terms. For a fixed pair of endpoints the signed total differential therefore acts on a singleton, an identity pair, or the complex with dimensions one, two, and one obtained by tensoring two identity pairs. [BimoduleAugmentation.lean](BimoduleAugmentation.lean) checks that the augmentation is surjective, sends the generator at the augmented pair to one, and kills all other basis vectors. The next step is to assemble the total differential and verify exactness on each endpoint pair.

[BimoduleTotalDifferential.lean](BimoduleTotalDifferential.lean) assembles the projective terms and the signed total differential. It lowers the right degree with coefficient one and the left degree with the sign determined by the right degree. The endpoint support file also checks that each one-step path survives and each two-step product within either factor vanishes.
[BimoduleTotalAugmentation.lean](BimoduleTotalAugmentation.lean) extends the surjective augmentation to the degree-zero total term, using its unique bidegree.
[BimoduleTotalBasis.lean](BimoduleTotalBasis.lean) combines the corner bases into a basis of each total term. Its basis vectors are the inclusions of the individual path pairs in their bidegree summands.
[BimoduleTotalAction.lean](BimoduleTotalAction.lean) checks that the total differential preserves the two path endpoints. It sends a basis vector to the signed sum of the two lower bidegrees, with a term zero if the corresponding path pair is forbidden.
[EndpointContraction.lean](EndpointContraction.lean) checks the finite coordinate identities for the endpoint blocks on each integer unit vector. The differential squares to zero. Away from the augmented endpoint pair, the signed differential and the contracting map compose in both orders to give the identity on the surviving coordinates.
[EndpointLinearContraction.lean](EndpointLinearContraction.lean) extends those identities from integer unit vectors to arbitrary coordinate vectors in any additive commutative group. In particular, the calculation holds over the coefficient field in every characteristic.
[BimoduleEndpointCoordinates.lean](BimoduleEndpointCoordinates.lean) checks that the endpoint coordinates determine each element of a total term and that arbitrary coordinates on the valid indices reconstruct such an element. [ResolutionOfExactAugmentation.lean](ResolutionOfExactAugmentation.lean) packages the resulting projective terms, differential, and augmentation into a projective resolution once exactness has been supplied. The remaining bridge is to identify the total differential in these coordinates with the checked grid differential.
[BimoduleCoordinateDifferential.lean](BimoduleCoordinateDifferential.lean) checks that the actual total differential agrees with the grid differential at every endpoint coordinate. It proves the formula on the path basis and extends it by field linearity. The support masks account for forbidden paths, and the left branch uses the Koszul sign on the corresponding grid row.
[BimoduleContractingMap.lean](BimoduleContractingMap.lean) reconstructs the contracting map on the projective terms from the grid coordinates. [BimoduleTotalExact.lean](BimoduleTotalExact.lean) checks that the actual differential squares to zero and that the augmented sequence is exact. The augmentation detects the single exceptional endpoint coordinate, and the contraction constructs a preimage for every cycle.
[BimoduleResolution.lean](BimoduleResolution.lean) packages the exact complex as a projective resolution of the simple bimodule with left vertex 6 and right vertex 0. [BimoduleHomDegreeSix.lean](BimoduleHomDegreeSix.lean) proves that every map from its degree-six term to the regular bimodule vanishes. [BimoduleHomPathContraction.lean](BimoduleHomPathContraction.lean) checks that precomposing a path-valued corner map with a path pair preserves its coefficient and concatenates the paths.
[BimoduleFiveCocycle.lean](BimoduleFiveCocycle.lean) checks a closed degree-five cochain. It sends the generator at bidegree (2,3) to the path from 2 to 3 and the generator at (3,2) to zero. [BimoduleDifferentialGenerators.lean](BimoduleDifferentialGenerators.lean) identifies the two differential branches on generators. The final obstruction is to check that any coboundary has the same path coefficient on these two generators, since only their common predecessor (2,2) has a surviving corner in the regular bimodule.
