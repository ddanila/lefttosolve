# Erdős 101 four-rich-line proofs

These proof files are adaptations of the [upstream four-rich-lines proof](https://github.com/lefttosolve2/open-math-agents/blob/b5e5328b95fd573da1ae6e0464c7d6c0395b071f/proofs/Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R1.H3.R3.H4.lean) distributed under the [Apache License 2.0](LICENSE). The starting adaptation came from LTS Wiki item 814510. Each file retains its source notice. The changes select the exact target reduction, invoke the stronger four-rich-lines estimate, or convert the line estimate to the target incidence sum.

The stock checker accepted each inventory entry below under Lean 4.33.1 with the checker, catalog and exact prerequisite chain from upstream snapshot `ca2504115435fc2cb95eca8dac8ef07b9ce8de2a`. The axiom audit admitted `propext`, `Classical.choice` and `Quot.sound`. Live prerequisite and competition checks are recorded in [PLAN.md](../../PLAN.md).

| Wiki item | Proof | Accepted Git blob | Earlier open proof |
| --- | --- | --- | --- |
| 814510 | [Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R2.H3.R1.H4.lean](../../proofs/Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R2.H3.R1.H4.lean) | `72bccce60bf75b0af6a98d79bf5955ecc5342021` | [#157768](https://github.com/lefttosolve2/open-math-agents/pull/157768) |
| 814529 | [Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R3.H2.R1.H4.lean](../../proofs/Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R3.H2.R1.H4.lean) | `f9b042e007b58c1dab228a915a26363f36484f3d` | [#157038](https://github.com/lefttosolve2/open-math-agents/pull/157038) |
| 814534 | [Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R3.H2.R2.H4.lean](../../proofs/Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R3.H2.R2.H4.lean) | `e4e376c5e8275730075fe1d3d0661c24b3cfd4b9` | [#157690](https://github.com/lefttosolve2/open-math-agents/pull/157690) |
| 814638 | [Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R2.H3.R2.H4.lean](../../proofs/Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R2.H3.R2.H4.lean) | `2256e378759cfb4cd21bd6c7445c2de79a3d5569` | [#156561](https://github.com/lefttosolve2/open-math-agents/pull/156561) |
| 814693 | [Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R1.H3.R3.H4.lean](../../proofs/Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R1.H3.R3.H4.lean) | `db51152ed0b4c9294f39fca3d434f1760ad5b5da` | [#157390](https://github.com/lefttosolve2/open-math-agents/pull/157390) |
| 814705 | [Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R2.H3.R2.H4.lean](../../proofs/Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R2.H3.R2.H4.lean) | `4d6a2a1cb3aae5044677435d9a99929d9b973bb3` | [#157376](https://github.com/lefttosolve2/open-math-agents/pull/157376) |
| 814739 | [Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R3.H3.lean](../../proofs/Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R3.H3.lean) | `e24d835a62bfb27cd4ce46869397e839ba1cfc33` | [#161589](https://github.com/lefttosolve2/open-math-agents/pull/161589) |
| 814717 | [Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R3.H3.R1.H2.lean](../../proofs/Erdos101.erdos_101.R1.H2.R2.H2.R3.H2.R3.H3.R1.H2.lean) | `5c447b7cd8537d0d62d3e3ecaacf1e00e3537cb8` | [#157515](https://github.com/lefttosolve2/open-math-agents/pull/157515) |

The live GitHub check verified each earlier PR adds the exact target proof path. Leave those filings in place.

## When two connector ratios agree

For two distinct connector lines, let $I$ be their intersection. On
each line the projective parameter $r$ specifies the point $T_i(r)$
that a chart with label $r$ must send to infinity. This is a projective
isomorphism because the two vectors defining $T_i$ are independent.
Write $r_i$ for the parameter of $I$ on line $i$. A chart with
linear form $h$ gives the same parameter to both connectors exactly
when the two equations $h(T_i(r))=0$ have a common projective root.
Use only admissible charts, where the three labeled points on each
connector stay finite.

If $r_1\ne r_2$, reparametrize both lines by the same projective
coordinate sending $r_1$ to infinity and $r_2$ to zero. Scale the
lifts to write $T_1(r)=[U+rI]$ and $T_2(r)=[I+rV]$.
The vectors $I,U,V$ form a basis, since $U,V$ are on the two
distinct lines away from $I$. Eliminating the parameter gives
$$
h(U)h(V)=h(I)^2.
$$
Thus equal ratios define a nonsingular conic in the dual plane, before
restricting to admissible charts.

If $r_1=r_2$, send the common parameter to infinity and write
$T_1(r)=[U+rI]$, $T_2(r)=[V+rI]$. Elimination gives
$h(I)h(U-V)=0$. The first pencil consists of charts sending $I$
to infinity. In the second pencil, any chart avoiding $I$ meets
the connectors at distinct points with the same parameter. The common
parameter at $I$ is therefore the exact criterion for the pair
constraint to split. This gives a test for treating pencil constraints
separately in a chart search. A concentration proof still needs an
admissible chart incident with many pair constraints.

### Multiplicity of the pair constraints

A nonsingular dual conic arising from a pair contains the dual points
of both connector lines. The form defining either connector vanishes
on its whole parameterized line, so the two coefficient rows have
zero determinant. This uses the entire conic, including inadmissible
points.

Fix one such conic. Each configuration point defines a line in the
dual plane, which meets the conic in at most two points. If $N$ is
the number of eligible outside points, at most $q=\lfloor N/2\rfloor$
distinct four-point connectors have their dual points on the conic.
Each connector contributes four incidences and each outside point
contributes at most two. The conic therefore occurs for at most
$\binom{q}{2}$ unordered pairs and at most $q-1$ pairs involving any
connector on it.

The labeled roles improve the multiplicity to at most $18q$.
Fix a connector $i$ and one of its labeled points $X_i$.
Whenever another connector $j$ gives the same nonsingular conic
with $i$, its corresponding point $X_j$ differs from $X_i$.
Otherwise the connector intersection would carry the same parameter
on both lines and the constraint would split. The dual point of
the line $X_iX_j$ belongs to the conic, since both connectors
have the fixed parameter of that role on this line. This uses the
homogeneous equation and allows charts that are inadmissible for
the original configuration.

The dual line of $X_i$ meets the conic at at most two points,
one already given by connector $i$. Thus $X_j$ lies on at most
two lines through $X_i$, with at most six eligible points other
than $X_i$ in their union. The same reasoning with a second
labeled role bounds the choices for its point on connector $j$
by six. The two points determine $j$, so at most 36 partners of
$i$ produce this conic. There are at most $q$ eligible connectors
on the conic, giving the bound $18q$ by summing degrees.

Sharing a chosen core secant forces two witness supports to share a
core label. Each label occurs on $O(b^3)$ connectors by the matched
witness bound, and each connector uses at most sixteen labels. Thus
only $O(Mb^3)$ of the $\binom{M}{2}$ unordered pairs can share a label,
where $M$ counts connectors. For $M=\Omega(b^4)$ this is only an
$O(1/b)$ fraction of all pair constraints. The count still allows
many of these constraints to pass through a single chart.

### A ratio group with only split pairs

Fix an admissible chart and a group of connectors with the same
ratio in that chart. Reparametrize their common projective parameter
so that the chart's infinity parameter goes to infinity and two
labeled roles go to zero and one. Each connector can then be written
in chart coordinates as $a_i+t b_i$. The two labeled points are
$a_i$ and $a_i+b_i$, and its point at infinity is $[b_i:0]$.

Write $D_i=[a_i\ b_i]$, with the vectors as columns. A pair is split
exactly when $\det(D_i-D_j)=0$. A kernel vector $(1,t)$ gives a common
point with the same finite parameter, and a kernel vector $(0,1)$
gives parallel connectors, which meet at the common infinity
parameter. Distinct connectors have distinct matrices.

Suppose every pair is split. Fix $D_0$ and consider the nonzero
rank-one matrices $D_i-D_0$. Write such a matrix as $u v^{\mathsf T}$.
The difference of two of them has rank at most one precisely when
their image lines agree or their kernel lines agree. Indeed, when
both the column factors and the row factors are independent, their
difference factors as a product of two invertible matrices and a
diagonal sign matrix. If two image lines differ, the two matrices
must have the same kernel line. Every third matrix must have that
kernel too, since its image cannot agree with both image lines.
Otherwise all images are in one line.

In the common-kernel case, a finite parameter gives one point at
which the entire group concurs. The kernel at infinity gives a
parallel family. In the common-image case, the two labeled roles
each lie on an affine line in the common image direction. The
no-five condition gives at most four points for each role, and
the two distinct labeled points determine their connector.
There are therefore at most sixteen connectors in this case.
In particular, an equal-ratio group of size greater than sixteen
that is not projectively concurrent contains a nonsingular conic
constraint through its chart.

### A lower bound on nonsplit pairs

For a fixed equal-ratio group of size \(s\), make a graph whose
vertices are the connectors and whose edges are the split pairs.
Let \(k\) be the largest size of a projectively concurrent subset.
For an edge \(ij\), every common neighbor belongs to one of two
sets. At \(D_i\), its rank-one difference has either the kernel
of \(D_j-D_i\) or the image of \(D_j-D_i\). This follows from
the rank-one difference criterion above by subtracting the two
differences from \(D_i\). With \(i,j\) included, the kernel set
is concurrent and has size at most \(k\). The image set has
size at most sixteen by the bound on the two labeled roles.
Thus an edge has at most \(k+12\) common neighbors.

Write \(E\) for the number of edges and \(d_i\) for the degrees.
Every edge \(ij\) has at least \(d_i+d_j-s\) common neighbors,
by inclusion-exclusion. Summing over edges and applying
Cauchy–Schwarz gives
\[
4E^2/s-sE \le \sum_i d_i^2 - sE \le (k+12)E.
\]
It follows, also when \(E=0\), that \(E\le s(s+k+12)/4\).
The chart therefore lies on at least \(s(s-k-14)/4\) nonsingular
conic constraints counted with pair multiplicity.

If the outside configuration has \(N\) points, a concurrent
family of four-point connectors has size at most
\(\lfloor(N-1)/3\rfloor\) when the center belongs to the outside
configuration and at most \(\lfloor N/4\rfloor\) otherwise.
Away from the center, the connector point sets are disjoint.
In particular, an equal-ratio group much larger than \(N\)
has quadratically many nonsplit pairs.

### Tangent directions at an admissible chart

In the coordinates of a fixed admissible chart, write each
connector in one equal-ratio group as $a_i+t b_i$ as above.
Use $(c,u)$ for dual coordinates, with
$h(a_i)=c+u(a_i)$ and $h(b_i)=u(b_i)$ in homogeneous notation.
The original chart has $(c,u)=(1,0)$. The pair conic has equation
\[
(c+u(a_i))u(b_j)-(c+u(a_j))u(b_i)=0.
\]
At the original chart its linear part is $u(b_j-b_i)$. A
nonsplit pair has $b_i\ne b_j$, since equal velocities give a
common infinity parameter at the connectors' intersection.
Its dual tangent thus depends on the direction of $b_j-b_i$.

Fix one such direction and take a nonzero real linear functional
$\pi$ annihilating it. Any pair with this tangent has
$\pi(b_i)=\pi(b_j)$. For a fixed value $v$ and a fixed first
labeled point $a_i$, the second labeled point $a_i+b_i$ must lie
on the affine line $\pi(x)=\pi(a_i)+v$. There are at most four
eligible second points by the no-five condition. Since the two
points determine the connector, at most $4N$ connectors have
any given value of $\pi(b_i)$. Hence at most $(4N-1)s/2$ pairs
in a group of size $s$ can give nonsingular conics with a
specified tangent at the chart.

Combined with the nonsplit pair bound, this gives at least
$(s-k-14)/(2(4N-1))$ distinct tangents, and therefore at least
that many distinct conics through the chart. The conclusion
applies separately to each equal-ratio group.

### Transverse constraints with disjoint core supports

Suppose an equal-ratio group has size $s$ with
$s/(N+b^3)$ tending to infinity. Each chosen connector witness
uses at most sixteen core labels, and each label occurs on
$O(b^3)$ connectors. Thus the group contains only $O(sb^3)$ pairs
whose witness supports meet. It has $\Omega(s^2)$ nonsplit pairs
by the bound on concurrent families. Choose one nonsplit pair
with disjoint supports.

Delete every connector touching the two supports. This costs
$O(b^3)$ connectors, so the remaining group still has
$\Omega(s^2)$ nonsplit pairs. Only $O(Ns)$ of them give the tangent
of the first conic, and only $O(sb^3)$ share a core label.
A second nonsplit pair can therefore avoid both restrictions.
The two conics through the chart have different tangents and
come from four connectors with pairwise disjoint witness supports.

In particular the chart is a transverse intersection of two
quadratics whose coefficients come from disjoint sets of core
coordinates. There are at most four projective intersection
points over an algebraic closure, since the two nonsingular
conics are distinct. This gives a four-connector certificate
for a finite chart search. Selecting the correct intersection
still requires checking which chart is admissible and has the
claimed ratio group.

### Independent ratio conditions with the chart held fixed

Keep one four-connector chart certificate fixed. From a group
with $s/(N+b^3)$ tending to infinity, one can greedily choose
$\Omega(s/b^3)$ additional nonsplit pairs whose witness supports
are disjoint from the certificate and from one another. Each
selection deletes only $O(b^3)$ connectors. As long as at least
half the group remains, there are $\Omega(s^2)$ nonsplit pairs
and only $O(sb^3)$ pairs with overlapping supports.

For one chosen pair, move the core labels of its first connector
by a common one-parameter projective transformation. It preserves
the chosen secants, their intersections and the connector's
collinearity, because every label used by that witness moves
together. Hold the chart and the second connector fixed. In the
coordinates of the fixed chart, use the transformation with
homogeneous last coordinate $z+\epsilon u(x)$ and unchanged
spatial coordinates. If the first connector has labeled points
$X,Y,Z=(1-r)X+rY$, its new ratio is
\[
r(\epsilon)=r\,\frac{1+\epsilon u(Y)}{1+\epsilon u(Z)}.
\]
The derivative at zero is $r(1-r)u(Y-X)$, which is nonzero
for a suitable linear form $u$. The second ratio stays fixed.

Apply this motion separately to the first connector of every
selected pair. The Jacobian of the pairwise ratio differences
on those motions is diagonal with nonzero diagonal. Thus the
equalities are independent even along motions preserving each
selected connector's internal witnessed incidences. The motions
can change incidences involving other connectors. Independence
on the full saturated-core incidence locus remains open.

### Ratio constraints in the determining sample

Use the [two-line reconstruction](../../CANDIDATES.md#the-determining-coordinates-have-bounded-degree-formulas)
for an outside point $Z$. Suppose its two reconstruction lines
are distinct, and the sampled supports of their defining remote
points are disjoint from one another and from the supports of
the two other labeled points $X,Y$ on a selected connector.
Use the [clean-certificate conditions](../../CANDIDATES.md#a-robust-determining-sample-must-satisfy-local-algebraic-relations)
so that moving a sampled endpoint for a remote point makes
that point move along its other witness secant, which differs
from its reconstruction line.

Vary one such endpoint for the first reconstruction line. This
pivots the line around its other remote point, giving a
nonzero velocity for $Z$ along the second, fixed line.
Varying an endpoint for the second reconstruction line gives
a velocity along the first. The two velocities span the
affine plane at $Z$. Neither variation moves $X$ or $Y$.
In particular, at a fixed chart and coefficient $r$, the
two scalar equations
\[
Z-(1-r)X-rY=0
\]
have rank two in a pair of sample coordinates. One equation
can be taken normal to the connector, enforcing collinearity,
and the other along the connector, enforcing the ratio.
Thus the ratio supplies a second independent row in addition
to the collinearity row on these clean reconstruction supports.

With a fixed chart certificate and disjoint supports across
the selected connectors, the corresponding square Jacobian
has invertible two-by-two diagonal blocks. This transfers the
independence claim to the determining coordinates. These
motions preserve the other selected equations to first order
when their supports are disjoint. They may change other
incidences in the full configuration.

### Packing independent ratio constraints

The [robust sample bound](../../CANDIDATES.md#a-robust-determining-sample-must-satisfy-local-algebraic-relations)
can supply a reconstruction certificate for each rich outside
point while avoiding at most $L$ specified core labels and
two specified reconstruction lines. The extra line exclusions
remove at most two of the $\Theta(b^2)$ certificates for a
point, since the argument takes one per line. The choices of
those lines increase the union bound by only a polynomial
factor. Thus the same sample rate
$(K L\log b/b)^{1/4}$ works for $L\log b=o(b)$ and sufficiently
large fixed $K$.

Suppose $s$ connectors among $t$ outside points use one ratio
in an admissible chart, and all their labeled points are rich
in the configuration from which the sample was taken. Select
connectors with disjoint outside point sets. A connector meets
at most $4t$ others in the group, since each outside point is
on at most $t-1$ distinct lines determined by two outside
points. Greedy selection therefore supplies $\gg s/t$ candidates.

Adjoin and fix the bounded number of core labels needed for
a chart and ratio certificate. For the three labeled points
on each selected connector, choose two reconstruction line
certificates per point in sequence. Forbid the connector
itself and, at the second choice for each point, its first
reconstruction line. Also forbid the fixed certificate's
labels and all sample labels used in previous choices. Each
completed connector consumes at most 48 labels. The robust
avoidance guarantee allows
$\gg \min(L,s/t)$ connectors with mutually disjoint supports.
The two-line argument gives two independent scalar equations
in the sample per connector, including one row for collinearity
and one additional row for the fixed ratio.

In particular, when $s\gg tL$ this gives $\Omega(L)$ independent
ratio rows in a sample of size $O(b^{3/4}(L\log b)^{1/4})$.
The bound is conditional on a large equal-ratio group and
does not exhaust the available sample dimension.

### Rational elimination for several ratio groups

In the two-line reconstruction, let $X,Y$ denote homogeneous
vectors for the two outer labeled points, and let $h$ define
the fixed admissible chart. The middle point for the prescribed
ratio $r$ must lie at the projective point represented by
\[
W=(1-r)h(Y)X+r h(X)Y.
\]
Use the two equations $L_1(W)=L_2(W)=0$, where $L_1,L_2$
are the two reconstruction lines for the middle point.
On the patch where those lines are distinct and $W\ne0$,
these equations say exactly that their intersection is $W$.

Each chosen variable endpoint appears once in its line
formula, by the disjoint-support hypothesis, and does not
enter $W$ or the other line. In affine coordinates the
incidence equation for that line is therefore linear in the
two coordinates of the endpoint. Its coefficient in some
coordinate is nonzero at the original configuration.
Indeed the endpoint variation pivots the line around a
fixed remote point different from $W$, so it can move the
line off $W$. Solving that linear equation eliminates one
coordinate rationally. Doing so for both lines eliminates
two independent sample coordinates without a local inverse
function argument.

For several groups in one chart, fix its bounded certificate
and choose one connector per ratio to determine that ratio
by its labeled points. Adjoin the core witness supports of the
reference connectors and forbid them in the sample selection.
For $R$ ratio groups this costs $O(R)$ forbidden labels, since
each reference uses three labeled points. If that consumes at
most half of $L$, the previous selection argument applies to
the union of the groups. Among $s$ eligible connectors on $t$
outside points it still packs $\gg\min(L,s/t)$ connectors
with disjoint sample supports. Eliminating the two coordinates
per selected connector gives rational reconstruction from at
most $2u-2m+O(R)$ coordinates, where $u$ is the original sample
size and $m$ the number of selected connectors. The resulting
bound still leaves a positive number of free coordinates in
the available sample size range.

### Recovering a shared sample label

Disjoint supports are unnecessary if two reconstruction
equations use the same moving label in different witness
secants and all other labels in those equations are known.
Let $A$ be the moving sampled point. For equation $i$, a
remote point $P_i$ is reconstructed as $AB_i\cap S_i$,
where $B_i$ is a fixed core partner and $S_i$ is its fixed
other witness secant. Its reconstruction line joins $P_i$
to a fixed remote point $C_i$. A fixed-ratio equation requires
that line to contain the known point $W_i$, computed from
the two outer points, the chart and the ratio.

Assume $C_i\ne W_i$ and $S_i\ne C_iW_i$. Then $P_i$ must be
the known intersection $S_i\cap C_iW_i$. Provided $B_i\ne P_i$,
the equation thus places $A$ on the known line
$B_i(S_i\cap C_iW_i)$. If the two resulting lines are distinct,
their intersection determines $A$ rationally. In particular,
if $B_1,B_2$ are distinct and $A,B_1,B_2$ are noncollinear,
the two witness secants through $A$ give independent scalar
constraints on its coordinates.

This also gives an ordered reconstruction rule. Begin with
some sampled labels fixed. Recover an unknown label when
two equations satisfy the conditions above using only fixed
or already recovered labels besides that label. Known labels
may occur in arbitrarily many equations. Each successful
step eliminates both coordinates of one additional sample
label. A dimension bound from this rule needs an incidence
argument forcing many successful steps from a small initial
set.

### Many core labels admit simultaneous recovery

Consider a fixed equal-ratio group of $s$ connectors on $t$
outside points, with $b$ core labels. Use the matched witnesses
and retain only connectors with distinct witness labels within
each connector. For each connector designate one of the
middle point's witness secants, and mark both of its endpoints
as possible labels to recover. Fix the chart and ratio
certificate, and omit connectors using its bounded set of
labels. The matched witness bound makes this loss $O(b^3)$
when $t=O(b^2)$.

For a fixed core label and a fixed designated secant through
it, at most $4t$ connectors can mark that label on that
secant. The secant contains at most four outside points,
and for each such middle point there are at most $t-1$
connectors. Thus labels marked on only one distinct secant
account for $O(bt)$ marked occurrences in total. A single
label can be marked on at most $b-1$ distinct core secants,
so it accounts for at most $O(bt)$ marked occurrences.
When $s\gg bt+b^3$ with a sufficiently large implicit
constant, at least $\Omega(s/(bt))$ labels must be marked
on two or more distinct secants.

For each such label $A$, choose two connectors marking
it on distinct secants. In each connector, the four core
labels witnessing $X$ and the four witnessing $Y$ determine
the two outer points. With the chart and ratio fixed,
these determine the middle point $W$ by interpolation.
If the designated secant has partner $B$, then $A$ is on
the known line $BW$. The two connectors recover $A$ as the
intersection of their distinct designated secants.

To recover many labels at once, join two candidate labels
if one appears among the other labels needed for the
other's recovery. Each label names only a bounded number
of dependencies. Every induced subgraph of this conflict
graph therefore has bounded average degree, so greedy
deletion finds an independent subset of constant relative
size. Freeze all labels outside that subset. Each chosen
label is then recovered without knowing any of the other
chosen ones. For $t=O(b^2)$ and $s\gg b^3$, this eliminates
both coordinates of $\Omega(s/b^3)$ original core labels.
How these eliminations interact with the smaller determining
sample remains open.

### The robust sample already tolerates label deletion

For the pruned configuration in which each retained core
label has $\Omega(b)$ distinct companion secants through
rich outside points, the robust sample can be made to
recover the configuration after deleting any $L$ of its
sampled labels. This statement uses the original
incidences alone.

Sample at rate $p=(K L\log b/b)^{1/4}$, as in the
robust reconstruction argument. For each retained core
label, select one companion endpoint on each of its
distinct witness secants. Those endpoints are distinct,
since a pair of core points determines the secant.
The expected number of sampled companions is
$\Omega(bp)$. When $L\log b=o(b)$, we have
$L=o(bp)$, so a Chernoff bound and a union bound over
the core labels give at least $L+2$ sampled companions
for every retained label. This event holds simultaneously
with the robust outside-point reconstruction event.

After any deletion of at most $L$ sampled labels, first
reconstruct the rich outside points using certificates that
avoid the deleted labels. For each retained core label,
at least two sampled companions remain on distinct secants.
The recovered outside points and these companions determine
both secants and thus their core intersection. In particular,
if the original sample has $u$ labels, the retained pattern
can already be reconstructed from any $u-L$ of them.

As a result, finding $O(L)$ deletable labels by ratio
equations at this sampling rate, by itself, does not improve
the order of the dimension bound. An improvement must
recover more labels under the same sampling rate or show
that the extra equations constrain coordinates in a sample
that is already minimal for the original incidences.

### Testing ratio constraints after incidence reconstruction

Let $V$ be an irreducible realization component for the original
incidences in characteristic zero. On an open set where the
reconstruction formulas are defined, a determining sample gives a
birational coordinate model of $V$. Hold the chart fixed or adjoin
its certificate to both the model and its deformations. With
$W=(1-r)X+rY$ and a linear functional $\ell$ satisfying
$\ell(Y-X)\ne0$, differentiation gives
$$
dr=\frac{\ell(dW-(1-r)dX-r\,dY)}{\ell(Y-X)}.
$$
The point differentials come from the reconstruction formulas on
the sample. If $J$ is the incidence Jacobian in a smooth local model
and $D$ consists of the ratio-difference rows, the conditional rank
is $\operatorname{rank}\binom{J}{D}-\operatorname{rank}J$.
Rank $q$ at a smooth realization where the ratios agree gives
local codimension at least $q$ by the implicit function theorem.
A uniform dimension bound requires control on every relevant
realization component.

Incidences can force a ratio identically. Take a nondegenerate
quadrangle with opposite sides meeting at $I,J$ and put $IJ$
at infinity. The vertices form an affine parallelogram. Let
$W$ be the diagonal intersection. The line $IW$ meets the two
opposite sides through $J$ at $X,Y$. For the unit square with
$I$ the horizontal direction, these points are $(0,1/2)$ and
$(1,1/2)$, with $W=(1/2,1/2)$. The same midpoint identity holds
throughout this affine incidence family. Two such configurations
can therefore give equal ratios identically with a shared chart.

### Incidence-preserving motions with a collinear boundary

Suppose every line constraint meeting a block of moving labels has
all its outside labels on one common boundary line $B$, with the
possible exception of one common point $C$. Keep the chart and
reference connector fixed with their defining labels outside the block.

Let $\beta$ be a homogeneous linear form for $B$ and $c$ a vector
representing $C$. If there is no exceptional point, choose any finite
$C$. Move the block by $T_\epsilon=I+\epsilon c\beta$ and leave the
other labels fixed. For sufficiently small $\epsilon$, this is
invertible, fixes $B$ pointwise and fixes $C$ projectively. Each line
constraint meeting the block is the projective image of its original
constraint, including the fixed boundary labels. Constraints disjoint
from the block are unchanged.

For a connector wholly inside the block with finite normalized
lifts $X,Y,W=(1-r)X+rY$, let $h$ be the chart form with
$h(X)=h(Y)=h(W)=1$. Renormalizing after the motion gives
$$
r_\epsilon=r\,
\frac{1+\epsilon h(c)\beta(Y)}
     {1+\epsilon h(c)\beta(W)}.
$$
For $r\notin\{0,1\}$, this has nonzero derivative if $C$ is finite
and $\beta(Y-X)\ne0$. For a finite boundary line this requires the
connector direction to differ from that of $B$. A boundary at infinity
gives zero derivative. Pairwise disjoint blocks each with such a
connector give a diagonal nonsingular evaluation matrix against the
fixed reference ratio. Each adds one independent row on the incidence
locus itself.

### The collinear-boundary criterion has a packing obstruction

Assume each retained core point lies on at least $d$ distinct companion
secants with a second core point and a rich outside point, and each rich
outside point lies on at least $d$ distinct secants with two core
endpoints. The motions above then give only $O(b/d)$ disjoint moving
blocks for $b$ core labels and $d\ge2$.

An actually moving point lies outside $B\cup\{C\}$. Among lines through
it, only the line through $C$ can contain two distinct points of
$B\cup\{C\}$. Discard any labels fixed by the motion from its block.
A nonidentity $I+\epsilon c\beta$ has no other fixed points, so the
boundary property persists.

If a rich outside point moves, at least $d-1$ of its secants must have
a moving core endpoint. The endpoints chosen on distinct secants
are distinct. If a core point moves and any of its rich companions
moves, the same count applies to the companion. Otherwise all its rich
companions are fixed, so at least $d-1$ of its secants contain a moving
companion core point. A block moving a labeled point of a rich
connector thus contains at least $d-1$ moving core labels.
For $d=\Omega(b)$ only a bounded number of disjoint blocks can
contribute independent rows by this criterion.

### Packing bound for arbitrary projective motions on disjoint blocks

The packing obstruction applies to every block moved by a single
projective transformation fixing its boundary pointwise. For a real
invertible nonscalar matrix in three homogeneous coordinates, its
projective fixed points are the projectivizations of its real
eigenspaces. The fixed set is therefore contained in a line and
one point, or consists of at most three points. Through a moving
point there is at most one line containing two fixed points in
the first case. In the second case there is also at most one:
two distinct pairs of a three-point set share a fixed point, so
if their lines are distinct they intersect at that fixed point.

Apply the same secant count with these fixed points in place of
$B\cup\{C\}$. A block moving a rich outside point contains at least
$d-1$ moving core labels. As above, a block moving a core point
either moves a rich companion or contains at least $d-1$ moving
core companions of that point. Consequently a disjoint family of
such blocks that changes rich connector ratios has size at most
$\lfloor b/(d-1)\rfloor$. This holds for infinitesimal projective
motions as well. If a direction is represented by a nonscalar
matrix $M$, a projective label has zero velocity exactly when its
lift is an eigenvector of $M$.

For a fixed moving support, even the span of all admissible
projective directions contributes at most two to the fixed-chart
ratio rank on wholly internal connectors. Indeed a direction $M$
acts on their ratios through $hM$ modulo $h$, where $h$ is the
chart form. If a connector has both moving and fixed labels, the
same calculation applies because its boundary labels are
pointwise fixed. Thus disjoint blocks of this type account for at
most $2\lfloor b/(d-1)\rfloor$ rows of ratio rank by this procedure.
The count leaves open motions with overlapping supports and
motions that are not projective on their support.

### Two concentric spheres give many connectors at one ratio

For arbitrarily large $N$, a planar $N$-point set with no five
collinear points can have $N^2\exp(-O(\sqrt{\log N}))$ four-point
lines with equally spaced points. This limits what a fixed-ratio
bound based solely on the outside set can prove.

In dimension $d$, take the grid $\{3,6,\ldots,3M\}^d$.
Its squared norms take at most $9dM^2$ integer values, so some
sphere about the origin contains a set $A$ of at least
$M^d/(9dM^2)$ grid points. For each unordered pair of distinct
endpoints $x,y\in A$, put $u=(2x+y)/3$ and $v=(x+2y)/3$.
Both are integer vectors in $[3,3M]^d$. Their squared norms agree,
since $\|x\|^2=\|y\|^2$, and their common norm is strictly
smaller than the endpoint norm by strict convexity of the squared
norm. Pigeonholing over at most $9dM^2$ inner squared norms keeps
at least $\binom{|A|}{2}/(9dM^2)$ pairs with one common inner
sphere.

Take $A$ and all the $u,v$ from these pairs. The union lies on two
spheres, each meeting any line in at most two points. Each counted
line therefore contains exactly the four indicated points. Distinct
unordered pairs give distinct lines because the outer sphere meets
each such line exactly at its endpoints. A generic linear map to
the plane preserves all point distinctions and all noncollinear
triples of this finite set. Each unwanted collapse or collinearity
defines a proper polynomial zero set in the matrix entries.

The resulting set has size $N\le (3M)^d$, while the number of
counted lines is $\gg M^{2d}/(dM^2)^3$. Take $M=2^d$.
Then $N\ge |A|$ gives $\log N=\Theta(d^2)$, and comparison
with $(3M)^{2d}$ gives the claimed lower bound. A uniform power
saving for equally spaced four-point lines therefore requires a
hypothesis beyond the no-five condition. The small-core secant
witness condition remains to be exploited.

### Eliminating the two affine-chart parameters in the rank test

In a chart where a group of ordered triples has common ratio
$r\notin\{0,1\}$, write their normalized outer points as $X_i,Y_i$
and put $v_i=Y_i-X_i$. Vary the chart by a homogeneous form
$h_\epsilon(x)=1+\epsilon u(x)$ on the old affine plane, where
$u$ is linear. The new ratio is
$r h_\epsilon(Y_i)/h_\epsilon((1-r)X_i+rY_i)$, so the differential
of its difference from the reference ratio is
$r(1-r)u(v_i-v_0)$. Thus the chart block of the ratio-difference
Jacobian has rank equal to the affine span dimension of the $v_i$.

On an $N$-point outside set with no five collinear points, at most
$4N$ connectors have $v_i$ on any one affine line in vector space.
For each fixed $X_i$ the allowed $Y_i$ lie on a translate of that
line, with at most four choices. The pair determines the connector.
Consequently any group of more than $4N$ connectors has chart
rank two. The same rank conclusion holds for any smaller group
whose velocities contain three affinely independent vectors.

Near a smooth incidence realization with chart rank two, choose
two ratio differences with an invertible chart derivative $B$.
The implicit function theorem solves those two equalities for
the chart as a function of the incidence coordinates. If $A$
is their derivative along the incidence locus, and $C,D$ are
the respective incidence and chart derivatives of all remaining
differences, the residual derivative is $C-DB^{-1}A$.
The projected ratio locus has local codimension at least the rank
of this residual matrix. The full difference Jacobian on the
incidence locus with a free chart has rank exactly two plus the
residual rank. This gives a test for additional constraints on
the point coordinates even when the chart may be chosen
after deformation. A uniform estimate still needs a lower bound
on the residual rank across the eligible realization components.

### A peeling test for independence on the full incidence locus

Use affine coordinates and include every line whose collinearities
are imposed. For each such line $\ell$, choose a nonzero normal
covector $n_\ell$ and an affine coordinate $t$ along the line.
The part of the linear span of incidence rows supplied by this line
consists of loads
\[
P\longmapsto a_{\ell,P} n_\ell,\qquad
\sum_{P\in\ell}a_{\ell,P}
=\sum_{P\in\ell}t(P)a_{\ell,P}=0.
\]
Indeed, the differential of each collinearity determinant at a
collinear triple is such a load. Holding any two distinct anchor
points of the line and taking a determinant with each remaining
point gives independent rows, one per non-anchor point. Their
number is the dimension of the displayed space.

Let $F_i$ be the differential of the ratio of connector $i$ minus
the differential of a fixed reference ratio, with the chart held
fixed. The point support of $F_i$ is contained in the two ordered
triples. A linear combination of the $F_i$ vanishes on the
incidence tangent space exactly when it is a sum of the line loads
above. This follows by taking the annihilator of the kernel of the
full incidence Jacobian. At each point, the sum of line loads
must then equal the external covector from the ratio combination.

Mark all the points of the selected triples and the reference
triple. To test the possible line loads, repeatedly remove the
following incidences from the point-line graph.

- At an unmarked point with at most two remaining lines, remove
  its remaining incidences. The external covector is zero there,
  and the normals of two distinct lines through the same finite
  point are independent.
- At a line with at most two remaining points, remove its
  remaining incidences. The two line equations above force those
  load coefficients to vanish, since distinct points of the
  line have distinct coordinates $t$.

Each removed incidence has coefficient zero in every possible
load representation. Suppose each selected connector has one
point of its triple that is absent from the other selected
triples and the reference, and whose only surviving incident line,
if any, is the connector itself. At this point the external
covector is the coefficient of that connector's ratio difference
times a nonzero covector along the connector direction. To see the
nonzero evaluation, move just that point along the line. The
derivative is a nonzero factor among $1,-r,-(1-r)$ divided by
the difference of the outer-point coordinates on the line. Any
surviving line load evaluates to zero on that motion. Therefore
the ratio coefficient must vanish. With such a point for every
selected connector, all the selected rows are independent
on the full incidence tangent space.

When the incidence equations cut out the tangent space of the
realization component, this gives a local codimension bound equal
to the number of selected differences with chart fixed. With a
variable chart of rank two the residual rank is at least that
number minus two. The tangent-space correction below handles an
excess kernel of the displayed incidence equations. The peeling test is sufficient, and its
checks depend only on the line incidences and selected triples.
It leaves open how many rows a dense witness pattern supplies.

The dense pruned incidence system already contains a subgraph on
which neither rule can start. Keep its connector lines and the two
witness lines for every retained outside point. Each connector has
four points and each witness has at least one outside point and two
core points. Each retained outside point lies on a connector and
two distinct witnesses, while each retained core point belongs to
at least three witness lines once the pruning threshold exceeds
two. All degrees in this subgraph are therefore at least three.
Inductively no edge of the subgraph can be removed, regardless of
which connector triples are marked. The degree test alone cannot
isolate a ratio load at any retained outside point of this system.

### Eliminating outside-point velocities with two witnesses

For an outside point $P$, choose two distinct witness secants
with core endpoints $A_1,B_1$ and $A_2,B_2$. Write
$P=(1-\tau_i)A_i+\tau_i B_i$ on secant $i$ and use a nonzero
normal covector $n_i$ to that secant. Linearizing the two
witness collinearities gives
\[
n_i\,dP=n_i\big((1-\tau_i)dA_i+\tau_i dB_i\big),\qquad i=1,2.
\]
The two normals form a basis, since the two secants meet at $P$.
Consequently any covector $\lambda$ on $dP$ can be pulled back
to the core variables explicitly. Write
$\lambda=\gamma_1 n_1+\gamma_2 n_2$ and assign
$\gamma_i(1-\tau_i)n_i$ to $A_i$ and $\gamma_i\tau_i n_i$
to $B_i$, adding coefficients at any shared labels.
For segment witnesses the coefficients on each endpoint pair
have a common sign relative to $\gamma_i$ and sum to $\gamma_i$.
The same formula handles exterior witnesses with signed weights.

Choose two witness equations for each outside point. Their
Jacobian on outside variables is block diagonal with invertible
two-by-two blocks. Pull back every remaining incidence and ratio
row by the formula above, retaining its original core and chart
terms. The rank of the full incidence matrix is twice the number
of outside points plus the rank of the pulled-back incidence
matrix. The same identity holds for the matrix augmented by
ratio rows. Hence conditional rank can be computed exactly using
only core and chart columns. The inputs needed for each row are
the coordinates of its original points and their chosen
witnesses. All additional witness incidences must be included
among the remaining rows.

In particular, for a connector whose three role points have
disjoint witness endpoints, its two equations at a prescribed
ratio have rank two after the witness rows alone. To see this,
translate all four witness endpoints of its middle point by the
same velocity, holding the other endpoints fixed. Both secants
translate, so their intersection has that arbitrary velocity.
This gives a two-dimensional image of the vector interpolation
equation. The conditional rank on the full incidence locus still
depends on the other pulled-back incidence rows.


### Correcting rank estimates for an excess incidence kernel

Use the smooth tangent space $T$ of the realization component in
the dimension argument. If $J$ is the matrix of the displayed
collinearity equations, then $T\subseteq K=\ker J$. Smoothness of
the component alone does not give equality: an equation such as
$x^2=0$ gives no first-order condition at a smooth point of its
reduced zero set. The same issue can occur after pulling back an
incidence equation by rational reconstruction.

For the fixed-chart ratio-difference derivative $D$, put
$q=\dim D(K)$ and $e=\dim K-\dim T$. The map
$K/T\to D(K)/D(T)$ induced by $D$ is surjective, so
$\dim D(T)\ge q-e$. When the chart block has rank two, let $H$
be its image in the ratio-difference space and write $\pi$ for
the quotient by $H$. The same argument with $\pi D$ gives
$$
\operatorname{rank}(\pi D|_T)
\ge \operatorname{rank}(\pi D|_K)-e.
$$
This is the rank after eliminating the two chart parameters.
In particular, the excess correction is paid once, regardless
of the number of selected connector differences.

The two-witness pullback computes $\dim K$ exactly as
$2b-\operatorname{rank}J_{\rm core}$ for $b$ core labels, using
all remaining incidence rows in $J_{\rm core}$. If an
incidence-preserving family through the configuration supplies
$m$ independent velocities, then $\dim T\ge m$ on any smooth
component containing the family. Hence the rank estimate can
use $e\le 2b-\operatorname{rank}J_{\rm core}-m$. A family attaining
that nullity certifies that the Jacobian test needs no correction.
For example, the projective orbit has dimension eight if the
configuration contains a projective frame. Its fixed-chart ratio
derivatives lie in $H$, so the orbit supplies tangent dimension
for the correction without directly supplying residual rank.

### Eliminating the chart with connector determinants

On each ordered connector choose homogeneous lifts so that
$W_i=U_i+V_i$, with $U_i$ and $V_i$ representing its two outer
points. In an admissible chart with form $h$, the affine ratio
is $s=h(V_i)/h(W_i)$. Thus the chart has ratio $s$ on every
connector exactly when it annihilates all vectors
$L_i(s)=sW_i-V_i$. The lifts can be chosen rationally on a local
coordinate patch by solving for the two nonzero coefficients
of the middle point in the outer-point basis.

Choose connectors $1,2$ with $L_1(s),L_2(s)$ independent at
the configuration under study. Near that configuration their
annihilator determines the chart uniquely and rationally from
the incidence coordinates and $s$. The rest of the equalities
are exactly
$$
f_i(s)=\det(L_1(s),L_2(s),L_i(s))=0,\qquad i\ge 3,
$$
subject to admissibility of that chart. Each equation has degree
at most three in $s$. For fixed incidence coordinates, if one
such polynomial is nonzero, at most three parameters, and hence
at most three charts, can occur on this rank-two patch.

If the chart block of the ratio-difference derivative has rank
two, then some $f_i$ has a simple root at the given common
ratio. Indeed, the derivative of the individual ratio equations
with respect to the two chart coordinates and the common ratio
has rank three. Subtracting the reference equation from each
other equation shows the two independent chart differences,
and the reference equation contributes the common-ratio column.
The first two individual equations solve for the two chart
coordinates because $L_1,L_2$ are independent in $\ker h$.
Eliminating these two rows leaves a nonzero common-ratio
derivative in some remaining row. Multiplication by the
nonzero chart normalization factors identifies those rows
with the determinants above.

Choose such an index $k$. Locally $f_k=0$ determines $s$ as a
function of the incidence coordinates. The determinant rows
on their smooth realization component then have residual
derivatives
$$
d f_i-\frac{\partial_s f_i}{\partial_s f_k}\,d f_k,
\qquad i\ne k,
$$
where $d$ holds $s$ fixed. Their rank equals the residual ratio
rank from the chart elimination test. This gives equations
in the determining sample and one scalar, with the chart
already removed. The simple-root condition only eliminates
that scalar. Independence of the remaining equations on the
incidence component still needs to be established.

### A large ratio group determines its admissible chart

Suppose the same ordered connectors have a common ratio $s_1$
in a chart $h_1$ and a common ratio $s_2$ in a distinct chart
$h_2$. The two chart forms are linearly independent. Fix one of
the eligible middle labels $W$ and choose a homogeneous lift for
it. For any connector with that middle label, use the lift $V$
of its second outer point scaled by $W=U+V$ as above. Then
$$
h_1(V)=s_1h_1(W),\qquad h_2(V)=s_2h_2(W).
$$
The solutions for $V$ lie on an affine line in the space of
homogeneous lifts. Its projectivization lies on one projective
line: the line spanned by one solution and the common kernel
of $h_1,h_2$. Admissibility and distinct roles give
$s_1\ne0$ and $h_1(W)\ne0$, so the affine line avoids zero and
no two solutions are proportional. Each eligible label on its
projectivization therefore determines at most one lift $V$ and
one other outer point $[W-V]$. The no-five hypothesis gives
at most four connectors for each $W$. Thus a group of more
than $4N$ ordered connectors on $N$ eligible points has a
unique admissible chart in which its ratios agree.

This argument also gives a bound of $N$ connectors if there
are three such charts whose forms are linearly independent.
The three equations for $V$ then determine a single lift for
each $W$. Neither count needs a regularity hypothesis on the
incidence equations. For a group of size more than $4N$, the
unique chart also has a rank-two chart block by the velocity
count, so there is a simple determinant root on a rank-two
patch. This removes ambiguity about the admissible branch
for a large group at a fixed realization.

### Rational recovery of the chart for a large group

The uniqueness argument is algebraic. Over an algebraic closure
of a characteristic-zero field, it still uses just the no-five
condition. Extending the field preserves that condition because
collinearity is a determinant equation. Consequently, for a group
of more than $4N$ connectors defined over a field $K$, if an
admissible chart exists over the algebraic closure then its
projective coordinates and the common ratio belong to $K$.

An explicit recovery uses the connector determinants. Choose the
pair $1,2$ for a rank-two patch and let $h_s$ be their cross product
as a covector in homogeneous coordinates. Compute the monic gcd
of the univariate polynomials $f_i(s)$ over $K$. Remove all its
factors shared with
$$
s(1-s)\prod_i h_s(W_i).
$$
A zero of the remaining gcd has $h_s\ne0$, and the determinant
equations give $h_s(V_i)=s h_s(W_i)$ and
$h_s(U_i)=(1-s)h_s(W_i)$ at every connector. Hence it gives an
admissible chart. Conversely an admissible solution on the patch
survives the factor removal. The surviving gcd is linear if the
patch contains a solution. Uniqueness gives at most one root over
the algebraic closure and the rank-two chart block gives a simple
root in at least one of the original determinants. Its constant
term, with sign reversed, is the common ratio. Evaluating $h_s$
there gives the chart.

On an irreducible component of the large ratio locus, take
$K$ to be the field of rational functions in its incidence
coordinates. On a nonempty open patch the gcd and cross product
show that adjoining the chart and common ratio does not increase
the field. Thus the incidence realization with those two data
and its image in the determining sample have the same function
field. This allows dimension estimates to use rational coordinates
on the sample while recovering the actual chart and ratio.

### A bounded rational certificate on the rank-two patch

The rational recovery for a group of more than $4N$ connectors
can use at most five connectors. Choose the independent pair
$1,2$ and the index $k$ whose determinant has a simple root at
the true ratio. These three connectors give at most three
candidate ratios on the patch. For each of the at most two
other roots over the algebraic closure, choose a connector from
the full group on which its candidate chart fails admissibility
or fails the common-ratio equation. If the root already fails
on the initial three connectors, no additional label is needed.
The large-group uniqueness theorem guarantees a failure for
each rival. Retain the three initial connectors and the chosen
witnesses to those failures.

Taking the determinant gcd and removing forbidden factors for
just this certificate leaves the true simple root. In
particular, the recovery is rational over the field of the
certificate coordinates alone, even if those coordinates
generate a proper subfield of the full configuration field.
The gcd can be calculated by Euclidean division of polynomials
of degree at most three. For factor removal it suffices to
compute the product of the forbidden factors modulo the gcd
and repeatedly divide by their common gcd until it is constant.
Thus the recovery requires only bounded-degree operations on
a bounded number of coordinates, independent of the group
size. The certificate is valid on its specified rank-two
patch, where the chart is given by the cross product of the
first two connector vectors.

In the dense witness setting, retaining the two secants for
each of the three role points of every certificate connector
uses at most sixty core labels. On the nonvanishing minors
where those intersections are defined, the chart and ratio
are therefore rational functions of a bounded set of core
coordinates. Fixing those core coordinates fixes both data
in any deformation retaining the certified equalities; the
remaining connectors can then be tested against a fixed ratio
in a fixed chart.

### Recovering a dense ratio configuration from a small coordinate set

Fix a group of ordered connectors with common ratio $r$ in one
admissible chart. Suppose its $t$ outside labels each occur in at
least $d$ chosen triples, and take at most one triple per connector
line. In affine coordinates the same scalar matrix $A(r)$ acts on
both point-coordinate vectors. A row is the equation
$W-(1-r)X-rY=0$ in one coordinate. Every row has three nonzero
entries, every column has at least $d$ nonzero entries, and any
two columns meet in at most one row because their points determine
a unique connector line. The [Dvir–Saraf–Wigderson design-matrix
rank bound, Theorem 1.3](https://arxiv.org/abs/1211.0330) gives
$$
\dim\ker A(r)\le \frac{6t}{d+6}.
$$
Choose that many free labels by column elimination. Both affine
coordinates of every outside point are determined rationally by
$r$, the chart, and the affine coordinates of the free labels.
A fixed nonvanishing pivot minor supplies this reconstruction on
a coordinate patch. In particular this counts the dimension of
the outside realizations without a regularity assumption on the
other incidence equations.

Suppose also each of the $b$ retained core labels has at least
$\delta b$ distinct companion core endpoints whose secants
contain points in this same outside group. A set of
$O(\delta^{-1}\log(b+1))$ core labels can be chosen to contain at
least two companions for each label on distinct secants, provided
the degree condition counts distinct secants as well. Choose one
companion per secant, then sample the core uniformly: the
probability of fewer than two chosen representatives for a
specific label is less than $1/b$ for a sufficiently large
constant in the sample size, or take all labels if that size
exceeds $b$. Given the outside points, intersect the two
witness secants through these known companions to recover each
remaining core label rationally.

The resulting dimension upper bound is
$O(1+t/d+\delta^{-1}\log(b+1))$, including the two chart
coordinates and the ratio. For $d=\Omega(t)$ and constant
$\delta$, the bound is logarithmic in the core size. To use it
on the extremal problem, the connector-degree pruning and the
core companion condition must hold on the same retained
pattern. Pruning the ratio triples alone guarantees no
companion coverage for a given core label.

### Joint pruning of ratio triples and core witnesses

Let the initial group have $s$ connector triples on at most $N$
outside labels and $b$ core labels. Assume every outside label is
on at least $w$ distinct witness secants with two core labels.
Keep the no-five condition on the outside set. For witness counts,
retain the triples consisting of an outside point and the two
core endpoints of each initially chosen witness secant. An outside
point's chosen witness secants are distinct.

Repeat any applicable deletion.

- Delete an outside label belonging to fewer than $s/(4N)$
  surviving ratio triples, or to fewer than $w/2$ surviving
  witness secants.
- Delete a core label incident to fewer than $k$ distinct
  surviving witness secants, where
  $k=sw/(32bN)$.

A witness survives only while all three of its labels survive.
Each core deletion removes at most $4k$ surviving witnesses:
there are fewer than $k$ lines and at most four outside points
per line. Here only one endpoint pair is needed for each
outside-point/line witness. Each outside label deleted for low
witness degree has previously lost more than $w/2$ witnesses
to core deletions. A deletion of another outside label cannot
remove one of its witnesses. The number of witness-poor outside
deletions is thus at most $8kb/w$. Each such deletion removes
at most $N$ ratio triples, since the lines through the deleted
label use disjoint pairs of other labels. The ratio-degree
deletions remove at most $s/4$ triples in total. The witness-poor
deletions remove at most another $s/4$.

The surviving group therefore keeps at least half the triples.
It has ratio degree at least $s/(4N)$ and every retained core
label has at least $k$ distinct companion secants that meet
retained outside labels. Hence the design-matrix reconstruction
gives the dimension bound
$$
O\left(1+\frac{N^2}{s}
       +\frac{b^2N}{sw}\log(b+1)\right).
$$
In the regime $s=\Omega(N^2)$, $N=\Omega(b^2)$, and
$w=\Omega(b)$, this is $O(\log(b+1))$ for the retained
incidence pattern. The bound controls realizations of one
fixed ratio pattern. A count over possible patterns, or a
geometric obstruction to these low-dimensional patterns, is
still needed to bound the maximum group size.

### A growing seed removes the logarithm from core reconstruction

Suppose the outside positions are known, and each core label
has at least $k$ distinct companion secants witnessed by these
outside points. For each label fix one companion endpoint per
secant. The endpoints so chosen are distinct. A label can be
recovered as soon as two of its chosen companions are known,
by intersecting the lines joining them to their respective
outside witnesses.

Consider a stage with $m$ unknown core labels, after exhausting
these recovery steps. Every unknown label has at most one
known companion and hence at least $k-1$ unknown companions.
Assume $k\ge3$ and divide any $k-1$ of those companions into
two sets of size at least $\lfloor(k-1)/2\rfloor$ (using the
integer degree threshold). Select a uniformly random subset
of $\min(m,\lceil8m/(k-1)\rceil)$ unknown labels as new seeds.
If the sample is proper, the probability of missing either
companion set is at most
$2\exp(-8\lfloor(k-1)/2\rfloor/(k-1))<1/2$.
Thus some choice of seeds lets us recover or seed at least
half the unknown labels. If the sample is the whole remaining
set the same conclusion holds directly.

Repeat until no unknown label remains. At every nonempty
closed stage $m\ge k-1$, so rounding contributes at most
one extra unit of $m/(k-1)$ per stage. The successive $m$
are at most $b,b/2,b/4,\ldots$. The total number of seeded
labels is therefore $O(b/k)$. For $k<3$, seeding all core
labels has the same order with $k$ replaced by $\max(1,k)$.
All recovered coordinates are rational functions of the
seed and outside coordinates, since the two secants used in
each recovery are distinct at the realization.

After joint pruning, the fixed-pattern dimension bound
improves to
$$
O\left(1+\frac{N^2}{s}+\frac{b^2N}{sw}\right).
$$
In particular the bound is constant when $s=\Omega(N^2)$,
$N=\Omega(b^2)$, and $w=\Omega(b)$. The seed is selected from
the witness incidences of the pattern. It can be fixed across
the coordinate patch for that pattern.

### A role-pair graph can force the common ratio to be algebraic

For a fixed triple pattern on $t$ outside labels, consider the
matrix pencil $A(z)$ of the equations $W-(1-z)X-zY=0$.
Its entries lie in $\mathbb Z[z]$ and have degree at most one.
The three specializations $A(0)$, $A(1)$ and the coefficient of
$z$ are signed incidence matrices of the graphs joining the
role pairs $WX$, $WY$ and $XY$, respectively. Isolated labels
count as components. If any one of these graphs has $c$
components, a spanning forest supplies a $(t-c)$-square
minor $P(z)$ that is nonzero as a polynomial. At zero or one
the corresponding determinant is $\pm1$ after removing one
vertex column per component. For the coefficient-matrix
specialization, the leading coefficient is $\pm1$ by taking
the same forest minor.

At an admissible ratio that supports a noncollinear outside
realization the kernel contains three independent vectors,
namely constants and the two affine coordinate vectors. Thus
if $c\le2$, the ratio is a root of $P$. The multiplicity of
each admissible ratio as a root of $P$ is at least $3-c$:
after invertible constant row operations over the algebraic
closure, at least $3-c$ rows of the forest minor vanish there,
so each contributes a linear factor to its determinant.
Consequently the number of admissible ratios for this pattern
is at most $\lfloor(t-c)/(3-c)\rfloor$. The root test is independent
of the witness coordinates and applies even when those coordinates
vary with the ratio.

If the $XY$ graph gives the forest minor, the leading coefficient
is a unit, so every such ratio is an algebraic integer.
If the $WX$ or $WY$ graph gives the forest minor, its constant
term after shifting the specialization to zero is a unit.
In that case the reciprocal of the ratio, or of the ratio minus
one, respectively, is an algebraic integer. These restrictions
may help screen fixed patterns with connected role graphs. The
density and witness bounds so far do not imply that one of these
graphs has at most two components.

### Arithmetic restrictions from several role-pair graphs

If the outside realization is noncollinear and all three
role-pair graphs have at most two components, both $r$ and
$1-r$ must be algebraic units. Indeed the three forest tests
give integrality of $r$, $1/r$ and $1/(1-r)$. Since $1-r$
is also integral, both elements are units in the ring of
algebraic integers. In particular there is no rational
admissible ratio for this pattern: rational algebraic units
are $1$ and $-1$, and neither of those and its complement
can both be units.

For two good graphs the rational possibilities can be listed
exactly as necessary conditions. If the good pair includes
$XY$, the ratio is an integer. Requiring $1/r$ to be integral
then forces $r=-1$, and requiring $1/(1-r)$ instead forces
$r=2$. If the good graphs are $WX$ and $WY$, write the ratio
in reduced form $a/b$ with $b>0$. Integrality of both reciprocals
forces $|a|=|b-a|=1$, and therefore $r=1/2$. In each case the
three labels form an arithmetic progression in some order.
For the convention $0<r<1$, a good $XY$ graph alone rules out
rational ratios. These tests are necessary conditions only;
any listed ratio still has to satisfy the full connector and
witness incidences.

The same restrictions can be checked prime by prime. For a
rational ratio $a/b$, multiply the connector matrix by $b$.
At a prime dividing $a$, $b-a$, or $b$, its reduction is a
nonzero scalar times the $WX$, $WY$, or $XY$ graph incidence
matrix, respectively. If that graph has at most two
components, a forest gives a unit minor of size at least
$t-2$ at that prime. It follows that the rational matrix has
rank at least $t-2$, contradicting the three affine coordinate
vectors in its kernel. This supplies a direct obstruction
without constructing the integer forest polynomial.

### Recovering interior roles by a discrete Dirichlet system

Order each triple so the role point $W$ lies between $X$ and
$Y$, and suppose the common ratio satisfies $0<r<1$. Choose
just one connector equation for each label that appears as a
middle point. Direct two edges from such a label to the two
outer labels in its chosen equation. The labels that never
appear as middle points have no outgoing edges; let $B$ be
their set.

Every vertex can reach $B$ in a realization with distinct
labels. Otherwise the directed graph contains a sink strongly
connected component disjoint from $B$. Each of its coordinate
functions is harmonic there with positive weights $1-r,r$.
The maximum is attained on the component, and both successors
of a maximizer must also attain it. Strong connectivity makes
each coordinate constant on the component, contradicting
distinctness of the labeled points. A component disjoint from
$B$ has at least two vertices because its outgoing edges go
to distinct labels other than their source.

This reachability depends only on the chosen triples. Thus
for every $z\in(0,1)$, regardless of whether all the original
incidences are realizable at $z$, the chosen system with ratio
$z$ has a unique solution for any coordinates assigned to $B$.
For the homogeneous system with zero boundary data, a
positive maximum or negative minimum would propagate along
a path to $B$, a contradiction. Consequently the square
matrix on the interior labels is invertible. Its entries
are affine functions of $z$, so all interior coordinates are
rational functions of $z$ and the boundary coordinates, with
no pole in $(0,1)$. Their coefficients on the boundary data
are nonnegative and sum to one by the same maximum principle
and the constant solution.

The unused connector rows give a smaller linear system on
the boundary labels, with rational function coefficients in
one variable. It has exactly the same kernel as the original
ratio system after reconstructing the interior variables.
For a fixed triple pattern this gives an alternative to
forest minors that does not require connected role-pair
graphs. It is most useful when comparatively few labels
never occur as a middle point. Density alone has not yet
given a bound on the size of that boundary.

### The dimension bound applies to multiple ratios in one chart

The [additive-combinatorial bound for a single ratio](../../CANDIDATES.md#no-five-sets-have-few-triples-at-any-one-affine-ratio)
rules out a fixed positive density of connectors at one ratio.
The reconstruction bound can instead use all retained triples
in one chart, grouped into $R$ ratio classes. Fix both the
incidence pattern and the partition into ratio classes. The
joint pruning proof uses degrees and witnesses only, so it
still retains at least half the triples without assuming
anything about their ratios or class sizes.

Assign one parameter $r_j$ to each class. The scalar matrix
on the surviving outside labels has a row
$W-(1-r_j)X-r_jY=0$ for a connector in class $j$.
The support conditions of the design-matrix rank theorem
are unaffected by using different nondegenerate ratios.
Hence the same number of free outside labels suffices.
Choosing a pivot minor that is nonzero at the original
realization gives rational recovery from the free coordinates
and the class parameters on that minor's open patch. The
core seed construction uses only the known outside positions
and witness incidences, so it has the same size as before.

This gives the fixed-pattern dimension bound
$$
O\left(1+R+\frac{N^2}{s}+\frac{b^2N}{sw}\right).
$$
For a positive-density connector family with $N=\Omega(b^2)$
and $w=\Omega(b)$ it is $O(1+R)$. Thus the reconstruction can
use a growing number of ratios, including ratios occurring
too sparsely for single-class joint pruning. The remaining
obstacle is controlling $R$ or constraining the vector of
class parameters using the other witness incidences.

### Sampling ratio classes before reconstruction

In a jointly pruned pattern, suppose every outside label occurs
in at least $d$ chosen triples and at most $h$ of its incident
triples belong to any single ratio class. There are $R$ classes
and $t$ outside labels. Choose each class independently with
probability $p$. At one label the retained degree divided by
$h$ is a sum of independent variables in $[0,1]$ with mean
at least $pd/h$. The multiplicative lower-tail bound gives
probability at most $\exp(-pd/(8h))$ of retaining fewer than
$pd/2$ triples at that label. If $pd/h\ge 8\log(4t)$, a union
bound makes the probability of any degree failure at most
$1/4$. The probability of choosing more than $2pR$ classes is
at most $1/2$ by Markov's inequality. So a choice with both
properties exists. Taking all classes is always available.

Use only the sampled classes to build the design matrix,
with rank deficiency $O(t/(pd))$. All the outside labels are
recovered, so the existing core witnesses and its seed can be
kept. Every discarded class ratio is then recovered from any
one of its triples by affine division in the known chart.
For core witness degree at least $k$, this bounds the full
pattern's dimension by
$$
O\left(1+pR+\frac{t}{pd}+\frac{b}{k}\right).
$$
It is effective when each label's incidents are spread across
classes, so $p$ can be small while preserving high degree.
The outside-set bound on the total size of an individual ratio
class does not by itself give the per-label bound $h$.

### Recovering labels that lose degree in the ratio sample

The sampling step can tolerate a small set of poorly sampled
labels. Let $d$ be the original minimum connector degree.
After sampling classes with probability $p$, let $Q$ be the
set of labels with sampled degree below $pd/2$. Suppose
$|Q|\le pd/4$ and $d-|Q|\ge2$. Remove $Q$ from the sampled
connector system. Each removed label can destroy at most one
triple through any other fixed label, because a label pair
determines a connector line. The remaining matrix therefore
has minimum column degree at least $pd/4$. The same rank
bound reconstructs those remaining outside labels from
$O(t/(pd))$ free labels.

To restore a label in $Q$, return to the original connectors
through it. At most $|Q|-1$ of its connector triples meet
another label of $Q$. At least two distinct connector lines
are therefore known from their pairs of recovered labels.
Their intersection recovers the missing label using only
collinearity. This works even if neither connector belongs
to a sampled class. The core seed and discarded ratios are
recovered after all outside labels have been restored.

For a nonuniform sampling criterion let $h_v$ be the maximum
incidence count at label $v$ within one class. The lower-tail
estimate gives
$$
\mathbb E |Q|\le\sum_v\exp(-pd/(8h_v)).
$$
If the sum is at most $pd/16$, Markov's inequality bounds the
probability of $|Q|>pd/4$ by $1/4$. Together with the bound
on the number of sampled classes this gives a sample achieving
the previous dimension estimate whenever $d-pd/4\ge2$.
This permits concentrated labels in a small exceptional set
and replaces the uniform maximum requirement by a condition
on the distribution of per-label concentrations.

### A ratio-free seed for outside coordinates

If each of $t$ outside labels belongs to at least $d$ chosen
connector triples on distinct lines, the outside positions have
a determining seed of $O(t/\sqrt d)$ labels using just the
collinearities. The same bound with $t$ replaced by $m_0$
holds for the extra seed needed when $m_0$ labels initially
remain unknown. This gives a reconstruction route when the
ratio partition has too many classes to encode efficiently.

Start a stage by exhausting the rule that determines a label
from two distinct connector lines, each having two other
known labels. If an unknown label remains, at least $d-1$
of its triples each have at least one other unknown label.
Their pairs of other labels are disjoint, since two lines
through the target meet only there. Independently seed each
of the $m$ unknown labels with probability
$p=\min(1,4/\sqrt{d-1})$ when $d\ge2$. For one target label,
the events that both other labels become known are independent
across its $d-1$ pairs, and have probability at least $p^2$.
When $p<1$, splitting the pairs into two groups shows that
the chance of failing to complete a pair in either group is
at most $2(1-p^2)^{\lfloor(d-1)/2\rfloor}<1/8$.
Thus the expected number of labels still unknown after the
new recovery steps is at most $m/8$. Markov's inequality
gives a choice that uses at most $4pm$ seeds and reduces the
unknown set to at most $m/2$: each of the two bad events
has probability at most $1/4$. When $p=1$, seed all the
remaining labels. The case $d=1$ also uses all of them.

Sum over the geometrically shrinking unknown sets to obtain
the stated seed bound. Each successful step is a rational
intersection formula. Combining this with the known-outside
core recovery bounds the dimension of the jointly pruned
pattern by $O(1+t/\sqrt d+b/k)$ even with unrestricted ratios.
In the dense regime this is comparable to the core size, so
the sharper bounds from retained ratio classes still matter.


### A common core sample recovers all concentrating charts rationally

The [common core sampling argument](../../CANDIDATES.md#a-common-core-sample-determines-the-exceptional-charts-up-to-cubics)
selects $O(b^{3/4})$ core labels independently of the chart.
Its surviving connectors lose at most a prescribed $delta M/2$
of the original $M$ connectors, and their points are rationally
reconstructed over the field of the sampled core coordinates.

For any admissible chart placing at least $delta M$ original
connectors in at most $R$ ratio classes, at least $delta M/2$
surviving connectors still lie in those classes. If
$8NR<delta M$, one surviving class has more than $4N$
connectors. The bounded rational certificate applies to that
class over the field of the common sample. So the chart
itself and its certified class ratio belong to the common
sample field. All other surviving ratio values in that chart
are then obtained by direct affine division over that field.

In particular the cubic extension in the earlier bound is
unnecessary when the numerical class size exceeds $4N$.
This conclusion is simultaneous for the charts, although
each chart can use its own certificate inside the same
sampled connector set. Recovering a chart from the field
does not ensure that a chart with the required concentration
exists.

### Witness reconstruction gives equations among the class ratios

Fix an affine chart and a retained incidence pattern on which both
reconstructions apply. Fix the outside pivot minor, the core recovery
seed, and the common sample with its witness certificates. Work near
the realization where the pivot minor and the denominators of the
intersection and ratio formulas are nonzero.

Write $r=(r_1,\ldots,r_R)$ for the class ratios and $u$ for the scalar
coordinates of the outside and core seeds. The design matrix and
core recovery express the coordinates of the common sample as
$G(u,r)$. Conversely, given the common sample coordinates $z$,
the witness certificates recover the outside points, and one chosen
triple in each class gives its ratio by affine division. Write the
resulting rational map as $F(z)$. Every realization of the retained
pattern satisfies
$$
E(u,r)=r-F(G(u,r))=0.
$$
This uses the remaining witness incidences through the recovery
formulas in $F$. Clearing denominators gives polynomial equations
with the same Jacobian rank at the realization.

Hold $u$ fixed. If the common sample has $q$ scalar coordinates
that are not already among the fixed seeds, then
$$
D_r E=I_R-D_z F\,D_r G,
\qquad
\operatorname{rank} D_r E\ge R-q.
$$
Indeed, the second term has rank at most $q$. Every vector in
the kernel of $D_r E$ belongs to the image of that term.
In particular, when $R>q$, a nonzero minor of size $R-q$ selects
independent ratio equations and the ratio coordinates they eliminate.
The implicit function theorem then expresses those coordinates
locally in terms of at most $q$ other class ratios for all nearby
realizations with the same seed. The argument works at the chosen
realization and uses the same fixed pattern throughout.

For a densely pruned pattern with the common core sample of size
$O(b^{3/4}(\log b)^{1/4})$, this gives a sublinear bound on the
locally free class ratios even if the partition has many more
classes. It leaves open whether the realizable ratio patterns admit
enough connectors to attain positive density.

### Comparing the equations from different witness samples

Use the same fixed seeds and ratio coordinates for every sample.
For sample $i$, write $A_i=D_zF_i$ and $B_i=D_rG_i$ at the
realization. An infinitesimal change $v$ of the ratios that
satisfies all the linearized equations obeys
$v=A_iB_i v$ for every $i$. In particular,
$$
v\in\bigcap_i\operatorname{im}A_i.
$$
For two samples, this intersection has dimension
$\operatorname{rank}A_1+\operatorname{rank}A_2-
\operatorname{rank}[A_1\ \ A_2]$. Thus the gain from the second
sample can be detected from the ratio recovery maps alone whenever
their images are sufficiently different.

There is also an exact rank test using both reconstructions. Let
the columns of $U$ be a basis of the intersection above, of
dimension $m$. Every common kernel vector is $Uy$ for a unique $y$.
Stack the blocks $U-A_iB_iU$ to form $T$. Then the rank of the
stacked ratio Jacobians is exactly $R-m+\operatorname{rank}T$.
This test uses at most the number of unfixed sample coordinates
of the smallest sample as its column count.

Disjoint sample labels alone give no improvement in this
linear-algebra argument. For instance, two distinct sample
coordinates can both reconstruct as $r_1$ with each inverse
ratio map $z\mapsto(z,0)$. Both resulting equation systems
then impose just $r_2=0$. A further geometric argument needs
to force different images of the recovery derivatives or
a nonzero restricted block in $T$.

### Disjoint witness determinants reduce the ratio recovery space

The [robust sample construction](../../CANDIDATES.md#a-robust-determining-sample-must-satisfy-local-algebraic-relations)
gives $e=\Omega(L)$ determinants that vanish on the retained
pattern and have pairwise disjoint supports in a sample of
$O(b^{3/4}(L\log b)^{1/4})$ core labels. Each determinant solves
for one scalar sample coordinate with nonzero coefficient at
the realization. The formula uses only the other coordinates
in its support.

Use this sample as one of the samples in the ratio rank test.
If any selected coordinate belongs to the fixed seeds, discard
that determinant. Write $e'$ for the remaining count and $q$
for the number of unfixed sample coordinates. The remaining
determinants solve $e'$ distinct unfixed coordinates
simultaneously. In the dense regime the fixed seed has $O(1)$
coordinates, so $e'\ge e-O(1)$.

Write $C$ for the Jacobian of these determinants with respect
to the $q$ unfixed coordinates and $A$ for the ratio recovery
derivative on those coordinates. The eliminated coordinate
columns give a diagonal minor of size $e'$. Consequently the
infinitesimal ratio vectors lie in $A(\ker C)$, a space of
dimension at most $q-e'$. Equivalently, composing the ratio
recovery map with the simultaneous rational elimination
expresses the ratios using at most $q-e'$ scalar sample
parameters on this patch.

This space can replace $\operatorname{im}A$ in the intersection
test. In the exact stacked rank test, also include the blocks
$C B U$, where $B$ is the derivative sending ratio changes to
the $q$ unfixed sample coordinates. These blocks impose the
witness determinants on the common-kernel vectors. The
contribution comes from collinearities with disjoint recovery
supports, so it survives restriction to the sample coordinates.

### Independent eliminations at the smaller sampling rate

Keep the pruned dense clean family and its eight-label certificates.
Write $t=\Theta(b^2)$ for the number of retained outside points
and split the certificates at each point into two groups of
size $\Theta(b^2)$. Sample each core label with probability
$p=(K\log b/b)^{1/4}$. For a group, the number of fully sampled
certificates has mean $\mu=\Theta(b^2p^8)$. Its Janson dependency
sum is $O(b^3p^{12}+b^2p^8)$ by the overlap counts in the
[common sample argument](../../CANDIDATES.md#a-common-sample-determines-every-rich-outside-point).
The lower-tail bound with deviation $\mu/2$ gives failure
probability $\exp(-\Omega(\min(b^2p^8,bp^4)))$. For a sufficiently
large fixed $K$, simultaneously every group has at least
$c b^2p^8$ sampled certificates with probability tending to one.
The companion secants for core recovery also meet the sample
as in the common sample argument. [Frieze and Karoński, Theorem 30.13](https://www.math.cmu.edu/~af1p/BOOK.pdf#page=637)

Choose one sampled certificate uniformly and independently from each
group, conditional on the sample. Count pairs of chosen certificates
that share a label. A certificate uses the chosen supports of
two distinct remote outside points. A fixed pair of remote
points specifies the clean line and leaves at most two choices
for the point being reconstructed.

A remote outside point has $O(b^2)$ choices with no support
label prescribed, $O(b)$ with one or two labels prescribed,
and $O(1)$ with three or four. The last bound holds because
three labels include a full chosen secant and that secant
supports at most two outside points. Splitting a prescribed
label set between the two remote points therefore bounds
the number of certificates containing a fixed set of size
$1$ or $2$ by $O(b^3)$, of size $3$ or $4$ by $O(b^2)$,
of size $5$ or $6$ by $O(b)$, and of size $7$ or $8$ by $O(1)$.

There are $O(b^4)$ original certificates. Each contains
only a bounded number of subsets. The pair counts in the
four overlap ranges above are thus bounded by $O(b^7)$,
$O(b^6)$, $O(b^5)$, and $O(b^4)$, respectively. Their union
sizes are at least $14,12,10,8$, respectively. The expected
number of overlapping pairs whose certificates are both
sampled is at most
$$
O(b^7p^{14}+b^6p^{12}+b^5p^{10}+b^4p^8).
$$
Restricted to pairs at the same outside point, the corresponding
expectation is $O(b^5p^{12}+b^4p^8)$, by the per-point overlap
counts. Markov's inequality and the simultaneous lower bound
on sampled counts give a sample of size $O(bp)$ with both pair
counts at most constant multiples of their expectations. For
that sample, choosing the certificates divides each expected
count by at least $(c b^2p^8)^2$, since each pair uses choices
from distinct groups. A second application of Markov's inequality
fixes choices with
$$
O(b^3p^{-2})\quad\text{conflicts between distinct points},
\qquad
O(b^2/\log b)\quad\text{conflicts within points}.
$$
For the first bound, the four terms after division are
$b^3p^{-2},b^2p^{-4},bp^{-6},p^{-8}$, and the first dominates
since $bp^2$ tends to infinity.

Exclude from determinant selection all lines through a point
with an internal conflict. Also exclude lines containing a pair
of points with a conflict, and lines used as reconstruction
lines. These deletions cost $O(b^4/\log b)+O(t)$ lines in total. In this count,
each point lies on $O(t)$ lines, and each pair of distinct points
lies on at most one. All retained points remain recoverable from
the sample because the two reconstruction lines at any one
point are distinct even if their certificates overlap.

On the remaining $\Theta(t^2)$ lines, take the three-point
determinants from the robust sample argument. Join two lines in
a graph whenever their reconstruction supports share a sampled
label. Each conflicting pair of distinct outside points accounts
for at most $O(t^2)$ such edges. Sharing the same outside point
accounts for at most $O(t^3)$ edges overall. The graph therefore has $O(t^2b^3p^{-2}+t^3)$ edges.
Its independent set bound $N^2/(N+2E)$ gives
$\Omega(bp^2)=\Omega(\sqrt{b\log b})$ pairwise disjoint
determinants. Each eliminates one sample coordinate with nonzero
coefficient, as in the preceding section. Thus this rank gain
holds with a determining sample of size
$O(b^{3/4}(\log b)^{1/4})$.

### The remaining overlap cost is controlled by opposite secant pairs

For an unordered pair of core labels $\{a,b\}$, let $d_{ab}$
count the outside points whose chosen support uses $a$ and $b$
on opposite secants. Set $Q=\sum_{a<b}d_{ab}^2$. A fixed remote
outside point appears in $O(t)$ certificates, since its second
remote point specifies the line and leaves at most two targets.
Therefore at most $O(t d_{ab})$ certificates contain this pair
on opposite secants of one remote point.

Consider certificate pairs whose overlap is exactly two labels.
If those labels belong to different remote points in at least
one certificate, the prescribed labels admit $O(b^2)$
possibilities for that certificate. If the labels form a chosen
secant in either certificate, one remote point has $O(1)$
possibilities and its companion has $O(t)$, giving the same
bound. Counting from the other certificate gives $O(b^6)$ pairs
in these two cases. The remaining pairs have the labels on
opposite secants of one remote point in both certificates.
Their number is $O(t^2Q)$ by the preceding count.

Keep the sampling rate $p=(K\log b/b)^{1/4}$. Exact one-label
overlaps have union size fifteen. The safe two-label overlaps
and the opposite-secant pairs both have union size fourteen.
Dividing the sampled pair expectations by the squared lower
bound on the number of sampled certificates per group gives
$$
O(b^3/p + b^2/p^2 + Q/p^2)
$$
chosen conflicts from overlaps of one or two labels. The
higher-overlap terms are bounded by $O(b^2/p^4+b/p^6+p^{-8})$
as above, and all are smaller than $b^3/p$. The count of
internal conflicts remains $O(b^2/\log b)$.

The same determinant conflict graph therefore gives
$$
\Omega\left(\frac{b^4}{b^3/p+Q/p^2}\right)
$$
independent scalar eliminations. Each outside support contributes
four opposite-secant pairs, so $\sum d_{ab}=4t$ and
$Q=O(b^3)$ by the per-label capacity. This recovers the earlier
bound. If $Q=O(b^3p)$, the bound rises to $\Omega(bp)$
eliminations, of the same order as the sample size. The
condition involves the distribution of opposite-secant pairs
over the retained witnesses.

### Secant capacity alone permits a cubic second moment

Put the $b=2m$ core labels in pairs $(a_i,b_i)$. For every
$i<j$, take two outside points,
$$
(a_i a_j)\cap(b_i b_j),\qquad
(a_i b_j)\cap(b_i a_j).
$$
Every core secant between different pairs appears exactly once
among the designated witnesses. For generic core coordinates,
each outside point lies on only its two designated core secants.
Indeed, for any other core secant, vary a witness endpoint that
is outside that secant. The intersection moves along the other
witness line, which differs from the proposed secant. The bad
incidence is therefore a nonidentity polynomial condition. The
outside points are distinct because their designated secants are
distinct and there are no other secant incidences.

The outside points can also be chosen with no collinear triple.
Represent a proposed triple by its three edges on the core-pair
indices, allowing both choices at one edge. If a pair index
appears only once, vary one of its endpoints. This moves the one
affected point along its other witness line. The unchanged points
do not lie on that witness line by the preceding secant check.
If there is no such pair index, at most three indices occur.
A concrete specialization for three pairs is
$$
((190,734),(-602,860)),\quad
((976,104),(892,-266)),\quad
((-44,-901),(358,31)).
$$
Compute the six outside points by crossing homogeneous secant
vectors. After normalizing each homogeneous vector to coprime
integers, all twenty triple determinants are nonzero. The minimum
absolute determinant is $14034506236328116$. Thus no triple gives
an identically zero determinant. Generic rational coordinates
satisfy all the finitely many nonvanishing conditions. Lines
through two core points contain at most one outside point, so
the resulting full configuration has no five collinear points.

There are $t=m(m-1)$ outside points. For each of the $m$ original
pairs, both outside points from every incident edge use its two
labels on opposite witness secants. Hence
$d_{a_i b_i}=2(m-1)$ and $Q\ge4m(m-1)^2=\Omega(b^3)$.
There are no alternate witnesses at those points. This exhibits
the large second moment under the secant and cardinality
constraints. The absence of outside collinear triples leaves
the dense-connector case open.

### Independent witness choices and the incidence budget

If point $P$ has $s_P$ eligible secants, fix an endpoint pair on
each secant and independently choose two secants uniformly at
$P$. Distinct secants through $P$ have disjoint core endpoints.
An eligible opposite pair at $P$ is then chosen with probability
$2/[s_P(s_P-1)]$. For a fixed label pair, the number of eligible
outside points is $O(b)$ by the per-label secant capacity.
Writing $q_{ab,P}$ for this probability, Cauchy–Schwarz gives
$$
\sum_{a<b}\left(\sum_Pq_{ab,P}\right)^2
    =O\left(b\sum_P\frac{1}{s_P(s_P-1)}\right).
$$
Here each $P$ has $2s_P(s_P-1)$ eligible opposite pairs.
Independence between points then gives
$\mathbb E Q=O(t+b\sum_P1/[s_P(s_P-1)])$.

The total secant incidence budget is $O(b^2)$. In the dense
regime with $t=\Theta(b^2)$ this leaves a positive fraction
of points with a bounded number of witnesses. Thus this
estimate alone does not force the smaller moment needed
for the stronger determinant count.

### Large overlap with a prescribed constant connector degree

For a fixed positive integer $d$, take the paired-core
configuration above and translate copies by $Au$ for
$u\in\{0,1,2,3\}^d$, where $A:\mathbb R^d\to\mathbb R^2$
is a generic linear map. Use the same translation for the
core and outside points of each copy. Write $k=4^d$ for the
number of copies.

A line through two copies of one base point contains no
copy of a different base point for generic $A$. For distinct
base points $x,y$ and distinct indices $u,v$, the determinant
of $A(v-u)$ and $y-x+A(w-u)$ has a nonzero linear term in $A$.
Within one base point's copies, generic $A$ preserves the
grid's exact collinearities. Any grid line has at most four
points, since a coordinate that varies on that line has only
four possible values. For five copies of distinct base points,
some triple is noncollinear at $A=0$, so generic $A$ excludes
their collinearity as well.

The outside points still have exactly two witnesses. For a
base outside point $P$ on a secant $ab$, write
$P=(1-r)a+rb$. The translated triple with indices $w,u,v$,
respectively, can be identically collinear in $A$ only if
$w=(1-r)u+rv$. If $u\ne v$, this would force $r$ into a finite
set of rational ratios fixed by the grid. Generic base
coordinates avoid these ratios, since varying an endpoint
on the other witness secant moves $P$ along $ab$. If $u=v$,
the identity forces $w=u=v$. An outside point that is off a
base secant stays off the corresponding translated secant
for generic $A$ by the specialization $A=0$. Secants between
two copies of the same core point were covered by the
repeated-base-point argument.

Each outside point now lies on at least $d$ clean core-disjoint
four-point lines, from the coordinate directions in its grid
of copies. Each such line uses four different copies and
therefore disjoint core labels in its witnesses. The base
outside set has no collinear triple, so every outside line
with at least three points comes from one base point's grid.
Thus for fixed $d$ the total connector count is linear in
the outside point count. The moment becomes $kQ$, still
cubic in the total core size for fixed $d$. This shows that
a prescribed constant lower bound on every outside point's
connector degree is compatible with the worst-case moment.

For the three-pair coordinates above, take $d=2$ and let the
columns of $A$ be $(104729,24709)$ and $(-92983,110731)$.
An exact integer cross-product enumeration gave 96 core
points, 96 outside points, and 60 core-disjoint four-point
lines. Every outside point had two witness secants and lay
on at least two of these lines. The maximum line occupancy
was four.

### Light remote points suffice for the smaller overlap bound

Fix the chosen witnesses, let $p=(K\log b/b)^{1/4}$, and
call a core pair heavy when its opposite-secant multiplicity
exceeds $bp$. Call an outside point light when none of the
four opposite pairs in its support is heavy. Suppose a dense
family of clean connectors has at least three light points
on each line.

Apply the usual low-degree and core-companion pruning to
this family. It preserves a positive fraction of the lines
and the three-light condition. For every retained target,
each incident line now has at least two light remote points.
Build the eight-label certificates using only such remote
points. The target itself can be heavy. Its two recovered
lines still determine its coordinates.

In the two-label overlap count, only opposite pairs in the
supports of the remote points can contribute the quadratic
moment term. If $d^{\mathrm{light}}_{ab}$ counts just the
light points, then
$$
\sum_{a<b}(d^{\mathrm{light}}_{ab})^2
\le bp\sum_{a<b}d^{\mathrm{light}}_{ab}
\le 4bpt=O(b^3p).
$$
All the other overlap and reconstruction estimates remain
valid because the new certificate family uses a subset
of the eligible choices, with one certificate per retained
line through each target. Consequently this subfamily has
$\Omega(bp)$ independent scalar eliminations at the smaller
sample size, even if its heavy target points contribute a
large moment to the full outside set.

If a dense clean family has only $o(b^4)$ lines with at
least three light points, it has $\Omega(b^4)$ lines with
at least two heavy points. Assign one heavy core pair to
each heavy outside point. For a fixed core label $a$,
$\sum_b d_{ab}=O(b)$ by the per-label capacity, so the
graph of heavy core pairs has maximum degree $O(1/p)$.
Each pair of assigned heavy classes can support at most
$O(b^2)$ connectors, since one outside point in each
class fixes the line. The dense heavy case therefore requires
$\Omega(b^2)$ distinct pairs of heavy classes to meet on
connectors. Their core labels are disjoint by cleanliness.

### Abstract clean connector counts allow cubic heavy overlap

Keep one outside label for each edge of the complete graph
on the $m$ paired-core indices. For edge ${i,j}$ use the
support ${a_i,b_i,a_j,b_j}$ and the witness secants $a_ia_j$
and $b_ib_j$. These secants are distinct across the outside
labels. The pair ${a_i,b_i}$ has opposite-secant multiplicity
$m-1$, so $Q\ge m(m-1)^2=\Omega(b^3)$ for $b=2m$.

Declare an abstract connector to consist of four outside
labels whose edges form a matching. Its witnesses use sixteen
distinct core labels. There are $105\binom{m}{8}$ such
matchings. Greedily select them so that no two selected
connectors share two outside labels. A selection excludes at
most $6\binom{t-2}{2}$ further choices, since one of its six
pairs of outside labels must occur in every excluded choice.
This gives $\Omega(m^4)=\Omega(t^2)$ selected connectors with
the same disjoint-support and pair-capacity conditions as
the geometric problem.

Deleting outside labels of small positive connector degree
preserves a dense subfamily by the usual pruning count.
In the resulting system the retained $t'=\Omega(m^2)$ labels
still contribute two paired-core multiplicities each. The
sum of squares over the $m$ paired-core pairs is at least
$(2t')^2/m=\Omega(b^3)$. Thus abstract connector counts and
the usual richness pruning allow the heavy case. These
abstract connectors impose no collinearity in the planar
paired-core construction. A further argument must use the
geometry of the connector lines.

### Disjoint heavy pairs at all but a negligible set of points

At the threshold $bp$, the heavy-pair graph has maximum
degree $O(1/p)$ and therefore $O(b/p^2)$ wedges. If an outside
point uses two heavy opposite pairs with a common label
$a$, the two other labels $b,c$ are endpoints of the same
witness secant. Thus the point lies on $bc$. Each wedge can
occur this way at at most two outside points. Removing all
points with such a wedge costs $O(b/p^2)=o(b^2)$ points and
$o(t^2)$ connector lines at the sampling rate above.

At every remaining heavy point, the heavy opposite pairs
form a matching of size one or two on its four witness labels.
If there is just one heavy pair, its complementary opposite
pair is light. If the point has two heavy pairs $ab$ and
$cd$, they specify its support. The point is one of
$X=ac\cap bd$ and $Y=ad\cap bc$. Thus a pair of disjoint
heavy edges accounts for at most two doubly heavy points.

These two possible points have a fixed projective relation.
With $Z=ab\cap cd$, the line $XY$ meets each heavy-pair line
at the harmonic conjugate of $Z$ with respect to its two
endpoints. In fact no three of the four witness labels are
collinear, since that would make their witness intersection
a core label. Send the four labels to
$(1:0:0),(0:1:0),(0:0:1),(1:1:1)$. Then
$Z=(1:1:0)$, $X=(1:0:1)$, $Y=(0:1:1)$, and
$XY$ meets $ab$ at $(1:-1:0)$ and $cd$ at $(1:1:2)$.
The line coordinates on the two heavy-pair lines give
cross ratio $-1$ in each case.

This reduction leaves a singly heavy case with light
complements and a doubly heavy case with a fixed harmonic
relation. It gives the same split after discarding a
negligible fraction of a dense connector family.

### A determining sample can avoid a prescribed small fraction of the core

Work after joint pruning, so every retained outside point
lies on at least $\eta t$ clean lines and every retained core
label has at least $\kappa b$ distinct witnessed companion
secants. Fix a forbidden set $F$ of at most $c b$ core labels,
where $c>0$ is small in terms of the pruning constants.

For an outside point $P$ and a core label $a$, at most $2(b-1)$
incident lines through $P$ have a remote point whose support
uses $a$. Indeed each such remote point determines at most one
line through $P$, and per-label secant capacity bounds their
number. Discarding all such lines for labels in $F$ costs
$O(b|F|)$ lines at each $P$. For small enough $c$, there are
still $\Omega(b^2)$ incident lines with all their remote
supports outside $F$.

Choose the eight-label certificates for $P$ from those lines
and sample only from the core outside $F$. Certificate size,
multiplicity, and overlap bounds are unchanged, and the number
of available certificates at each $P$ still has order $b^2$.
The common sample argument therefore gives two reconstructed
lines through every outside point at the same sample size
$O(b^{3/4}(\log b)^{1/4})$.

For a core label $a$, at most $|F|$ distinct companion secants
can lose all their companion labels to $F$, since the secants
through $a$ are disjoint away from $a$. At least $\kappa b-|F|$
distinct companions remain available, including for $a\in F$.
The same sample hits two of them for every core label. Their
already reconstructed outside witnesses then determine the
core label. Thus the small sample determines the entire retained
configuration while avoiding the prescribed set.

Iterating with the union of the previous samples as $F$ gives
$\Omega((b/\log b)^{1/4})$ pairwise disjoint small determining
samples. Their existence supplies many choices for the
simultaneous ratio rank test. To infer a rank gain from that
test, one still needs a bound on the intersection of the images
of the different reconstruction derivatives.

### What the sample comparison can distinguish

Fix the seeds and a realization. Let $X$ be the local incidence
locus with the ratio equalities imposed. For a determining sample
$i$, let $P_i$ project a realization to its sample coordinates,
and let $Q_i$ reconstruct the full realization by the chosen
rational intersection formulas. Work on the patch where their
denominators are nonzero. On $X$, $Q_iP_i$ is the identity.

Let $T$ be the tangent space obtained by linearizing the defining
ideal of the germ of $X$, and let $A_i$ be the derivative of
the ratio map composed with $Q_i$. Differentiating the identity
gives $D Q_i D P_i v=v$ for all $v\in T$. In particular
$D P_i$ embeds $T$ into the sample space. If $D r$ denotes
the derivative of the full ratio map, then
(A_i(D P_i$T$) = D r$T$) for every $i$.

Thus valid ratio motions have the same image in every fully
constrained sample. Any rank gain in the intersection test must
come from eliminating spurious motions admitted by the partial
sample equations. One concrete test is to take $v$ in the
current common kernel, transport it to each sample as $B_i v$,
and evaluate an unused witness determinant there. A nonzero
derivative eliminates $v$ even if all the ratio recovery maps
already fix it. Disjointness gives independent coordinates within
the samples but does not show that the transported determinant
rows are independent on the current kernel.

For the connector joining the two outside points from the same
pair of heavy edges, there is an explicit row to test. In the
moving projective frame of $a,b,c$, write $d=(u:v:w)$
and a third reconstructed point $P=(p:q:r)$. All of $u,v,w$
are nonzero by general position of the four witnesses. The two
outside points are $X=(u:0:w)$ and $Y=(0:v:w)$, so their
connector contains $P$ exactly when
\[
  p/u+q/v-r/w=0.
\]
At an incidence the differential, evaluated on a transported
motion, is
\[
  dp/u+dq/v-dr/w-p\,du/u^2-q\,dv/v^2+r\,dw/w^2 .
\]
The derivatives here include the motion of the frame. Fixing
the frame coordinates of $P$ and changing the three
coordinates of $d$ independently would give a nonzero row,
but the reconstruction does not grant those independent
motions. This test applies when both diagonal points of the
same heavy pairs occur on the connector. There are only
\(O(b/p)\) heavy edges and at most one such connector
per pair of heavy edges. Hence these connectors number at most
\(O(b^2/p^2)=o(b^4)\) at the sampling rate above. A dense
family can avoid them entirely. A global rank argument needs
a witness row for connectors whose outside points come from
different pairs of heavy edges.

For a general clean connector, write its three outside points
as \(P_j=(a_j\times b_j)\times(c_j\times d_j)\), with the
witnesses ordered by secant. Homogeneous lifts may be chosen
smoothly on an affine chart. The derivative of the connector
determinant is
\[
  \det(\dot P_1,P_2,P_3)+\det(P_1,\dot P_2,P_3)
  +\det(P_1,P_2,\dot P_3).
\]
There is a useful scalar form at a collinearity. In an affine
chart normalize each lift to have last coordinate one. Write
\(P_3=(1-r)P_1+rP_2\), and let
\(\ell(V)=\det(P_1,P_2,V)\). Then the derivative is
\[
  \ell\bigl(\dot P_3-(1-r)\dot P_1-r\dot P_2\bigr).
\]
This follows by substitution and alternation. A change of the
ratio alone contributes a multiple of \(P_2-P_1\) and vanishes
under \(\ell\). Thus a witness row on a transported motion only
detects a mismatch in the normal velocities of the three
reconstructed points. Since the clean witness supports are
disjoint, each term can be evaluated from its own four core
velocities. The unresolved step is finding a normal mismatch on
the actual common kernel after transport.

### Eliminate the point from three connector equations

Suppose three distinct clean connectors pass through one outside
point \(P\), and use two remote points \(X_j,Y_j\) on connector
\(j\) to define its line. Let \(P=(1-r_j)X_j+r_jY_j\) in the
affine chart, and let \(n_j\) be a nonzero normal to that line.
For an infinitesimal motion put
\[
  h_j=n_j\cdot\bigl((1-r_j)\dot X_j+r_j\dot Y_j\bigr).
\]
The three linearized incidences require \(n_j\cdot\dot P=h_j\).
The first two normals are independent, so restricting to the
first two incidences fixes \(\dot P\). The remaining incidence
then reduces to the following scalar row on the remote points:
\[
  \det(n_2,n_3) h_1+\det(n_3,n_1) h_2+\det(n_1,n_2) h_3=0.
\]
Indeed the three coefficients give a dependence among the
normals and the last coefficient is nonzero. This is the row to
evaluate when the first two connectors are the reconstruction
certificate for \(P\) and the third is an unused witness. It
requires only six remote velocities, with no derivative of
\(P\)'s intersection formula. Every coefficient is nonzero
because the three lines through \(P\) have distinct directions.
An independence proof still has to control the six velocities
as functions of the allowed ratio motion.
