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

## Three effective generators over an arbitrary field

The dimension-five conclusion for unequal socles holds over any field
with at most three effective radical generators. The case where the
source coatom omits a socle line was proved above. For a coatom
containing the socle, write W for its action plane, with dim J = 3.
The one-relation test bounds the target radical image by dimension two.

### A source plane with no ground-field rank drop

Assume every nonzero ground-field matrix in W has rank two. For a
linear functional on the two-dimensional source socle, project the
whole source action to that functional. This gives a three-by-three
matrix, with columns or rows indexed by the three-dimensional
effective top and J. Its determinant is a homogeneous cubic in the
two functional coordinates. There is a nonzero functional with
singular projected action over the ground field or an extension L of
degree three. Indeed, a nonzero binary cubic with no ground-field
projective root is irreducible. If the determinant is identically
zero, take any nonzero functional over the ground field.

Over L choose a nonzero radical vector j in the kernel of that
projected action. Evaluation at j on the source has rank at most one.
The single-entry presentation-rank test and base change imply
that evaluation at j on the target also has rank at most one.
Since W has dimension two, some member A of W over L kills j.
If its projective parameter is ground-field rational, A has rank two
and its kernel is a ground-field line. The target evaluation test
therefore gives a ground-field target matrix killing that line.

Otherwise the parameter of A has degree three, since it is defined
over L. In a fixed basis for W the three maximal minors are binary
quadratics. They cannot vanish simultaneously at this parameter,
since one of the quadratics is nonzero and the parameter has degree
three. The minors give the kernel of A, so evaluating the target at
the vector of minors produces a singular two-by-two matrix in the
target top and radical-image bases. If the radical image has
dimension less than two, this singularity condition is automatic.
Otherwise its determinant is a homogeneous binary quartic over the
ground field. It vanishes at the degree-three parameter. It is
either identically zero or divisible by the irreducible cubic of
that parameter, leaving a homogeneous linear factor. In both
cases there is a ground-field parameter where target evaluation
is singular. The source matrix there has rank two, giving the
desired cyclic match.

### A source plane with both ranks one and two

If all of W kills a line K, the test R/K gives at least one target
top direction killed by K. Indeed the source has two such directions
from W, and the target socle is larger by just one. Any rank-two
matrix in W then matches that target direction.

Otherwise choose a rank-one matrix e₁x in W, with x a covector, and
write a second generator as e₁y + e₂z in a source socle basis e₁,e₂.
The covectors x,y,z must be independent, since otherwise W has a
common kernel line. Let C be the third source action matrix and
choose a nonzero radical vector j satisfying z(j) = 0 and
C(j) in the line e₁. Two linear equations in three variables allow
such a ground-field vector. All source actions on j land in the
line e₁, so the single-entry test forces some target line to kill j.

If x(j) is nonzero, a member of W with rank two kills j: take the
linear combination with coefficient x(j) on the second generator
and coefficient −y(j) on the first. Otherwise j spans the common
kernel of x and z. Split the source coatom along the submodule with
top generated by e₁x and socle line e₁. The resulting action plane
is spanned by e₁x and e₂z and has a rank-two member with kernel kj.
Both choices give the cyclic comparison over the ground field.

### A source plane consisting of rank-one matrices

If W has common kernel K, the R/K test gives a target direction
killed by K. Otherwise W has common image and is defined by two
independent covectors. Let K be their common kernel, and put
R₀ = R/K. As an R₀-module the source coatom is D(R₀) ⊕ k: its
action identifies the top with the dual of the two-dimensional
radical, and its active socle is one-dimensional.

If all of the source is killed by K, the regular quotient test
implies the same for the target. Otherwise the K-annihilated source
submodule is exactly the source coatom, and the regular quotient
test forces the K-annihilated target submodule to have dimension
at least four. In either situation there is a target top direction
killed by K. A rank-one matrix in those directions immediately
matches a source matrix in W, since its covector belongs to their
two-dimensional span.

If there are two target directions killed by K, all of the target
is killed by K. Choose a nonzero j in J/K for which the third
source action matrix, modulo the common image line of W, vanishes
on a representative of j. Such a vector exists by taking the
kernel of that scalar functional on a chosen two-dimensional
complement to K. At its representative the source evaluation
has rank at most one. A target direction therefore kills the
representative and also kills K, so it has rank one on J/K.

The last possibility is a single target direction killed by K
and having rank two. Test with R₀² modulo the single relation
j₁e₁ + j₂e₂ for a basis j₁,j₂ of J/K. The test has dimension five
and top dimension two. Every map out of it lands in the
K-annihilated submodule. The source Hom dimension is 5 + 2 = 7
by dual-regular adjunction on the coatom. The target Hom dimension
is 8 − 2 = 6, since the K-annihilated submodule has dimension four
and its effective direction has rank two on the relation entries.
This contradicts Hom-order and finishes the case.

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
have no common real point. The cubic and quartic tests above explain why these particular pencils
cannot occur with the required Hom-order in the dimension-five case.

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

## Reducing to the effective radical of the coatom

The three-generator proof also applies when the source coatom
containing the socle, rather than the whole source, has at most three
effective radical generators. Let K be the annihilator of its action
plane in J. The test R/K gives at least four dimensions in the
K-annihilated submodule of the target.

If that submodule has dimension four, the source's K-annihilated
submodule also has dimension four and equals the source coatom.
Comparison against every R/K-module gives Hom-order of those two
submodules, and hence the desired target coatom. If the entire
source is annihilated by K, so is the target, and we can quotient
by K.

Otherwise the target is entirely annihilated by K while the source
coatom is precisely the K-annihilated part of the source. Choose a
linear complement J₀ of K in J and restrict to the split local
subalgebra k ⊕ J₀. Restriction preserves Hom-order by the
presentation-rank criterion: all test matrices over the subalgebra
are also test matrices over the original algebra, and the total
dimensions agree. The target and the chosen source coatom already
factor through the quotient, so comparisons of these modules over
the subalgebra give the same comparisons over the original algebra.

We can choose the complement so that the third source action stays
independent of the two coatom actions unless we are in the common
image case already proved. To see this, vary the complement by a map
from J₀ to K. The change to the third action ranges over all maps
from J₀ into its nonzero image on K. If this space has dimension
greater than two, some restriction is outside the coatom action
plane. Since the coatom action plane has dimension two, dim J₀ is
at least two. The only possible exception is dim J₀ = 2, the image
on K a line, and the space of changes equal to the coatom action
plane. In that case the coatom consists of rank-one actions with a
common image, and its proof above applies with the full J by testing
against R/K. In all other cases the split local subalgebra preserves
the source and target socle dimensions, and the three-generator
comparison applies there.

Thus a remaining unequal-socle dimension-five case must have a
source coatom whose two action matrices together use four
independent radical covectors.

## Disproof of the full statement over F₂

Let k = F₂, and let R = k ⊕ J with four radical generators j₁,j₂,j₃,j₄
and J² = 0. Take the five-dimensional modules M and N below. In each
array an entry jᵢ stands for the covector extracting that radical
coordinate. Action on the socle is zero. The arrays give the action
from the chosen top to the socle.

```text
M:  j₁  j₃  j₂+j₃       N:  j₂+j₃  j₁+j₂+j₄
    j₂  j₄  0               0      0
                            0      0
```

The source coatom M₁ retains the first two top directions and the
whole source socle. Its quotient is the one-dimensional simple.

For any finite test module, take a presentation with generators lifting
a basis of its top and with relations in J times the free module. Its
relation matrix is a quadruple of rectangular matrices P₁,P₂,P₃,P₄.
With D = P₂ + P₃, the relation maps on M and N have the ranks of
the following block maps, respectively.

```text
[P₁  P₃  D]          [D  P₁+P₂+P₄]
[P₂  P₄  0]
```

Over F₄ take α with α² + α + 1 = 0. Project the two source outputs
by `(u,v) ↦ u + αv`. On inputs of the form
`(y, α²y, x + α²y)`, the projected source output is
`D x + (P₁+P₂+P₄) y`. In fact the coefficient of P₃ cancels
and the coefficient of P₂ is α + α² = 1. This factors the target
relation map through the source relation map after field extension.
Rank does not change under extension, so the required rank comparison
follows. As the two modules have the same dimension, the presentation
criterion gives M ≤hom N.

The single test with two generators and relation matrix below proves
that no target coatom works.

```text
[j₁  j₃]
[j₂  j₄]
```

On M₁ the relation map has rank one. On any coatom of N, choose a
vector whose image in the top of N is nonzero. Such a vector exists
since the coatom has dimension four and the socle has dimension three.
Restrict both test-generator images to its span. The induced two-by-two
matrix of action coefficients has one of the following three pairs
of rows, according to which nonzero top vector was chosen.

```text
(0,1), (1,0)       (1,0), (1,1)       (1,1), (0,1)
```

Each has rank two over F₂. The relation map on the whole target coatom
therefore has rank at least two. The source and target coatoms both
have dimension four, so the test has strictly more Hom dimension into
M₁ than into the target coatom. This refutes the exact statement.
The [complete Lean disproof](../../proofs/mo-95972.lean) passed the
official checker against statement blob `48768f8134` and uses only
`propext`, `Classical.choice`, and `Quot.sound`. The rank argument uses
two copies over F₂ to implement multiplication by α directly.
The submission was verified against Git blob `e83dc2d85a` and its
full SHA-256 digest. [Live receipt 33962](https://lefttosolve.com/r/33962)

The independent checker exhausts the 65,536 two-by-two radical
relation matrices and all 15 target submodule hyperplanes:

```sh
python3 problems/mo-95972/check_disproof.py
```
