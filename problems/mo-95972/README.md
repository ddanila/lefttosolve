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
