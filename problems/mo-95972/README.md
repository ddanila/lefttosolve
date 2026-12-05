# MO 95972, Hom-order on maximal submodules

The finite check uses the split local algebra over F₂ with three radical
generators and square-zero radical. Both modules have three-dimensional quotient by the socle
and two-dimensional socle. It allows the radical of a module to be a proper
subspace of its socle. The general question also allows other algebras,
fields and dimensions. [Source question](https://mathoverflow.net/questions/95972/endomorphismrings-of-maximal-submodules)

Write a module as an effective top (T=M/operatorname{soc} M), a socle
(S), and an injective map from (T) into (operatorname{Hom}(J,S)),
where (J) is the algebra radical. Identify (T) with its image. A module
map from a test module ((U,V)) to ((T,S)) consists of a linear map
(g:V	o S) taking the action matrices of (U) into those of (T), the map
on quotients by the socle uniquely determined by (g), and an arbitrary
map (U	o S). The dimension of the arbitrary part cancels when comparing
targets with equal socle dimensions. The test only needs to count the
compatible (g).

Cyclic tests see the annihilator of each individual top vector. The script
exhibits two modules that pass all these comparisons in the proposed order,
although one source coatom has no target coatom passing the same comparisons.
A two-generator test rejects the original module pair. In particular, the
pair does not refute the full Hom-order claim.

The script tests all 1,395 three-dimensional subspaces of the six-dimensional
matrix space against 147 representatives whose tops have dimension at most two
and whose socles have dimension two. All 28,035 ordered pairs surviving these
necessary tests have the coatom property for the full Hom-order. For each
source coatom containing the socle the script finds a chain of splits that reaches a target coatom
up to a change of socle basis. Each split replaces a module by the direct sum
of a submodule and its quotient, which weakly increases all incoming Hom
dimensions by left exactness. The arbitrary-field argument below also handles coatoms that omit a socle line.

```sh
python3 problems/mo-95972/check_radical_square_zero.py
```

## Proof for this slice over an arbitrary field

Let both modules have three-dimensional quotients by the socle and
two-dimensional socles over a split local algebra (koplus J) with
(J^2=0). Suppose the full incoming Hom inequalities hold.

A coatom containing the source socle is represented by a two-plane
(Wsubset T_M). If its matrices all have image in a single line, use
the same two-plane as a test with that line as its entire socle. The Hom
inequality forces a nonzero map from the line to the target socle taking
the two-plane into (T_N). This gives an isomorphic target coatom after
including the extra simple summand. The same argument, using all three
source generators, handles a coatom omitting a socle line. In that case
(JM) is a line, and the test gives an isomorphic copy of the source
with its unused simple summand removed. Both modules then have the same
split simple summand.

It remains to consider planes (W) whose images together span the
two-dimensional source socle. If a compatible map (g:S_M	o S_N) is
invertible, (gW) gives an isomorphic coatom. If (g) has rank one but
(W	o gW) is injective, then (gW) gives a coatom obtained by splitting
off the kernel line of (g) as a simple summand. Such a split weakly
increases all incoming Hom dimensions by left exactness.

If (W) has two independent rank-one matrices with covector directions
(r,s), cyclic tests supply target matrices with those same directions.
When (r,s) are independent the supplied matrices are independent. If
their image lines are distinct, their plane is isomorphic to (W).
If the lines coincide, their plane comes from (W) by quotienting by the
socle line that identifies the two images and splitting it off. When
(r,s) are proportional, the single cyclic test for their common
annihilator forces a two-dimensional space of target matrices of that
direction, giving an isomorphic plane.

The test module (W) always supplies a nonzero compatible (g), since
the identity is compatible on the source. If (W) has no rank-one line,
such a (g) is injective on (W). The only case left is a unique
rank-one line. Choose socle basis vectors (e_1,e_2) and write
(W=langle e_1r, e_1u+e_2v
angle). If every nonzero compatible (g)
collapses (W), it must kill (e_1), and the target contains
(g(e_2)v). If (r,v) are independent, split the source coatom along
its rank-one submodule to get the plane (langle e_1r,e_2v
angle).
Use the cyclic test for (r) and the existing target matrix of direction
(v). Their plane gives the required coatom by the two-direction argument.

If (v) is proportional to (r), both the identity and the rank-one map
sending (e_2) to (e_1) and killing (e_1) are compatible on the source.
The same Hom test forces the compatible target-map space to have dimension
at least two. Since all of these maps kill (e_1), their possible images
of (e_2) span the target socle. The target therefore contains the
two-plane of direction (r) obtained by splitting the source along its
rank-one submodule. This proves the claimed coatom comparison in every
case of the stated slice.

## Finite screen with a larger target socle

When the target has a three-dimensional socle and a two-dimensional
quotient by its socle, the Hom profile must include the arbitrary maps
from the test top to each target socle. The unequal-socle checker does
that and compares all 1,395 source spaces with 386 target classes up to
socle basis change. The 147 tests with two-dimensional socles left
111,915 pairs. Adding tests with three-dimensional socles brings the
total to 548 tests and leaves 43,581 pairs.

One additional test detects the dimension of the module radical. Choose
a basis j₁, j₂, j₃ of J and quotient the free module R³ by the single
relation j₁e₁ + j₂e₂ + j₃e₃, where the eᵢ are the free generators.
Maps into a module A correspond to triples satisfying one equation
whose image is JA. The incoming Hom dimension is therefore
3 dim A − dim JA. Hom-order for equal total dimensions forces
dim JN ≤ dim JM. This test discards 9,540 additional pairs. All 34,041
surviving pairs have split-and-cyclic certificates.

For each source coatom containing the socle, first apply the equal-socle
split search. In a reachable module, choose a one-dimensional top subspace
whose action annihilator is contained in the annihilator of a target line.
The cyclic submodule and one additional simple summand compare to the
target coatom by splitting off the excess radical image. Left exactness
across the simple quotient of the cyclic submodule proves the comparison
back to the reachable module. These certificates establish the full
incoming Hom inequalities.

```sh
python3 problems/mo-95972/check_unequal_socles.py
```

### Source coatoms omitting a socle line

In the unequal-socle dimension-five case, suppose a source coatom omits
a socle line. This part works over an arbitrary field. The action on
the three-dimensional effective top takes values in a line. Its common
kernel I in J has codimension three. Testing Hom-order against R/I shows
that I annihilates the target as well, since it annihilates the entire
source and the two dimensions are equal. We may replace R by R/I. Maps
from any test into modules over the quotient factor through the quotient
of that test by I times the test.

With this replacement, dim J = 3 and the top identifies with the dual
of J. The source is D(R) ⊕ k and the coatom is D(R), where D(R) is the
linear dual of the regular module.

For any j₁, j₂ in J that are not both zero, use a test module X given by
the free module on u₁, u₂ modulo the relation j₁u₁ + j₂u₂. It has
dimension seven and top dimension two. Its Hom dimension into the
source is 7 + 2 = 9, by the dual-regular adjunction and the two free
scalar maps from the top. For the target, write T for its two-dimensional
action space. The incoming Hom dimension is 10 − dim(T(j₁) + T(j₂)),
by calculating the image of the same relation. The Hom inequality forces
this sum to have dimension at most one for every pair of radical
vectors. Thus the whole target action lands in one socle line.

Choose a target coatom given by any effective top line and the target
socle. Its action is a covector β on J with values in one socle line.
For a test with effective top U and socle equal to its radical, let L be
the kernel of the action map from U tensor J to JX. Maps into the chosen
coatom can have any socle component out of U. Their top component is a
linear functional on U that annihilates the image of L under contraction
with β. The total Hom dimension is thus at least 4 dim U − dim L =
dim X, which is the Hom dimension into D(R). A test with unused socle
splits off simple summands. Each contributes one to the Hom dimension
into D(R) and three into the chosen coatom. This proves the comparison
for every test.

## Unequal socles with at most two effective radical generators

The dimension-five conclusion holds over any field when the source
action factors through a quotient of J of dimension at most two.
The regular quotient test forces the same annihilator on the target.
After taking that quotient, assume dim J ≤ 2. A coatom omitting a
source socle line would require three independent action covectors,
so consider a source coatom containing the socle, with action plane W.

Suppose a line in W has action matrix A and the target has a line with
matrix B such that ker A is contained in ker B. The source submodule
defined by the line A and the whole source socle has simple quotient
in the source coatom. Its direct sum with that quotient is below the
target coatom on the line B. To see the latter, take the cyclic summand
on A, quotient it by the extra radical-image directions that B kills,
and split those directions off as simple summands. Left exactness
gives the comparison from the source coatom. It remains to find A and B.

If some A is injective, any nonzero line B works. In the remaining
case dim J = 2 and W is a plane of rank-one matrices. Two independent
rank-one matrices have either a common image or a common kernel:
otherwise their sum has rank two.

- If they have a common kernel K, the source has two independent top
  directions killed by K. The test R/K shows that the target has at
  least one such direction, since its socle is larger by just one.
- If they have a common image line, their covectors span the dual of J.
  Choose a matrix C completing the source action plane to its
  three-dimensional action space. Composing C with the quotient by
  the common image gives a covector on J. Choose a line K in its
  kernel. All source matrices send K into the common image line, so
  evaluation at a generator of K has rank at most one on the source
  top. Again R/K forces a target line killed by K. Some matrix in W
  has kernel K, as required.

For a higher-dimensional J the same common-image argument applies if
there is a nonzero covector in the span defining W whose kernel K is
sent by C into the common image line, and the restriction of C to K
belongs to the one-dimensional space of restrictions of W. This is
the exact additional condition needed by the R/K test in this argument.

An independent check of 777 finite pairs with at most two effective
generators found a direct cyclic match for every coatom containing the socle.

## Hom-order as a rank comparison

Over a split local algebra with square-zero radical, take a finite test
module with t chosen top generators. It has a presentation by Rᵗ with
kernel a subspace of Jᵗ. Choose a basis of that subspace and arrange its
coordinates as rows of a matrix P with entries in J. For any module A,
the incoming Hom dimension is t dim A minus the rank of the block
linear map obtained by applying the action of A to the entries of P.
This follows by assigning arbitrary images to the t generators and
imposing the displayed relations. Conversely every such matrix is a
presentation of a finite test. Thus for modules of equal dimension
the Hom-order inequalities are equivalent to reversed rank inequalities
for every rectangular block matrix of radical actions. The
one-relation radical test is the single-row case whose entries span J.

## Three effective generators and a constant-rank source plane

Over an algebraically closed field there is also a direct argument in
the unequal-socle dimension-five case when dim J = 3 and every nonzero
matrix in W has rank two. The one-relation test bounds the target
radical image by dimension two, so each target action matrix has rank
at most two.

The map from the projective line of W to the projective plane of J
sending a matrix to its one-dimensional kernel is a morphism, given
by the three maximal minors. It is nonconstant. If the kernel were a
fixed line, the whole pencil would descend to two-by-two matrices on
the quotient by that line. Its homogeneous determinant would vanish
somewhere on the projective parameter line, contradicting constant rank.
Its image is therefore a closed projective plane curve.

If some target matrix has rank one, the projective line defined by its
kernel meets that source curve. This supplies a source matrix whose
kernel is contained in the target kernel. Otherwise the entire target
action plane has constant rank two and its kernels form another closed
projective plane curve, by the same reasoning. Two projective plane
curves over an algebraically closed field meet, so there is a source
line and a target line with identical kernel. In either case the
cyclic comparison above gives the required coatom.

## Completing the three-generator case over algebraically closed fields

The remaining cases are action planes with a rank drop. The dimension-five
conclusion for unequal socles holds over an algebraically closed field with
at most three effective radical generators. Here is the rest of the proof
when dim J = 3 and the coatom contains the socle.

Suppose first that W contains rank-two matrices. If all of W kills a line K,
the test R/K gives at least one target top direction killed by K. Indeed
the source has two such directions from W, and the target socle is larger
by just one. Any rank-two matrix in W then matches that target direction.
This includes the case where the rank-two matrices have constant kernel:
they are dense in the parameter line, and the rank-one matrices also kill
that kernel by linearity.

Otherwise choose a rank-one matrix e₁x in W, with x a covector, and write
a second generator as e₁y + e₂z in a source socle basis e₁, e₂.
The covectors x, y, z must be independent. If they span at most a plane,
their common kernel is a line killed by W, the case just handled.
For the rank-two members of the pencil the kernels sweep the projective
line defined by z = 0, with just the point defined by x = z = 0 omitted.
That point is realized after a split: take the submodule with top
generated by e₁x and socle line e₁, then split off its quotient.
The resulting action plane is spanned by e₁x and e₂z, and a rank-two
member has kernel x = z = 0.

If a target action matrix has rank one, its projective kernel line meets
the projective line z = 0. Otherwise the target has a constant-rank
kernel curve, as above, and that curve meets the projective line z = 0.
At a point other than x = z = 0, use the corresponding source matrix
directly. At the omitted point, use the split source plane instead.
Both choices give the cyclic comparison.

Now suppose every nonzero matrix in W has rank one. If W has common
kernel K, the R/K test again gives the required target direction.
Otherwise W has a common image and is defined by two independent
covectors spanning a plane in the dual of J. Let K be their common
kernel, and write R₀ = R/K. As an R₀-module the source coatom is
D(R₀) ⊕ k: its active socle is one-dimensional and its action
identifies the top with the dual of the two-dimensional radical.

If all of the source is killed by K, the regular quotient test implies
the same for the target. Otherwise the K-annihilated submodule in the
source is exactly the source coatom, and the regular quotient test
forces the K-annihilated target submodule to have dimension at least
four. In either situation there is at least one target top direction
killed by K. A rank-one matrix in those target directions immediately
matches a source matrix in W, since their covectors are in the same
two-dimensional span.

If there are two target directions killed by K, a rank-one member
exists over an algebraically closed field. The whole target radical
has dimension at most two, and on the two-dimensional quotient J/K
the determinant of the resulting two-by-two pencil has a projective
zero. If the radical image has dimension at most one, all target
directions already have rank one.

The last possibility is a single target direction killed by K, with
rank-two matrix B. Take the test R₀² modulo the single relation
j₁e₁ + j₂e₂ for a basis j₁, j₂ of J/K. This test has dimension five
and top dimension two. Every map out of it lands in the K-annihilated
submodule. The source Hom dimension is 5 + 2 = 7, by the dual-regular
adjunction on the coatom. The target Hom dimension is 8 − 2 = 6,
since its K-annihilated submodule has dimension four and B has rank
two on the two relation entries. This contradicts Hom-order and
finishes the case.

## Extending the Hom comparison and descending a chosen coatom

The Hom-order hypothesis itself is preserved by arbitrary field
extension for equal-dimensional modules over a finite-dimensional
algebra. This uses the rank formulation for presentation matrices
with entries in the full algebra. Applying such a matrix to the
images of free generators imposes exactly the relations of the test
module, whether or not the radical is square zero.

For a finite extension L/k, replace each L-coefficient in a test
matrix by its matrix of multiplication on the k-vector space L.
After applying either module action, its rank over k is the degree
of the extension times the original rank over L. A violated rank
comparison over L would therefore give one over k. For arbitrary L,
a violated comparison involves finitely many coefficients, some
vanishing minors, and a specified nonzero minor. Put the coefficients
in a finitely generated k-subalgebra of L and invert that nonzero minor.
The residue field at any maximal ideal is finite over k by Zariski's
lemma. Specialization preserves the indicated vanishing minors and the
nonzero minor, giving a violation over a finite extension. This proves
the base-change claim.

Finding a common point of the two kernel curves does not by itself
give a ground-field coatom. Over the reals, start with the pencil
whose rows are (-t,s,0) and (0,-t,s), with kernel spanned by
(s²,st,t²). For positive r, transform its domain coordinates by the
invertible linear map sending (a,b,c) to (r(a−c),2rb,a+c).
The kernel conic in the transformed coordinates is
x² + y² = r²z². The pencils with r = 1 and r = 2 both have constant
rank two. Their projective conics meet over the complex numbers and
have no common real point. This example concerns the geometry of the
pencils. Establishing Hom-order for a proposed module pair requires
the separate presentation-rank comparisons.

In the exhaustive F₂ screen, all 70,854 occurrences of source coatoms
whose three nonzero matrices have rank two admit direct cyclic matches
after the necessary Hom tests. So the lack of rational intersections
for arbitrary pencils does not persist in that verified slice.

There is exact descent if a suitable coatom exists over the rational
function field k(t). Intersect it with the lattice in N over the discrete
valuation ring k[t] localized at (t). The intersection is saturated,
hence it and its quotient are free over that ring, with the original
generic ranks. It is invariant under the algebra action. Reducing
modulo t gives a submodule of the original dimension over k. In the
split local case a coatom is exactly a codimension-one submodule, so
the reduction is again a coatom. More generally, if the generic quotient
is the extension of a split simple k-module, the reduction is that
same simple module. Indeed the action factors through its annihilator,
and the quotient has the same dimension as the simple module over the
corresponding full matrix algebra.

For every fixed test over k, the presentation matrix for maps into the
specialized submodule is the reduction of its matrix on the lattice.
Rank can only decrease in reduction, so the incoming Hom dimension can
only increase. The source coatom has its original Hom dimensions after
extension. Thus the Hom inequalities hold simultaneously for the
reduced coatom. Iterating gives the same descent for a finite purely
transcendental extension.

A finite algebraic extension of degree n instead gives a weaker
consequence by restricting scalars. In the split local case, the chosen
coatom restricts to a submodule in n copies of the target, with quotient
n copies of the simple and with Hom dimensions at least those of n copies
of the source coatom. This follows from the Hom adjunction between
extension and restriction of scalars. Choosing a single target coatom
from that submodule remains a separate step.
[Field extensions and module degenerations](https://arxiv.org/abs/1506.05832)
