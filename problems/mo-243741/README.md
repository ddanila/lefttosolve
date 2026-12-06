# Pairwise coprime nonunit dimensions

A simple integral fusion ring of Frobenius type and rank
four or five cannot have nonunit dimensions all greater
than one and pairwise coprime.

Write those dimensions in increasing order as
d₁,…,d_n, with n=3 or 4. Each divides the total dimension
D=1+Σd_i², so their product divides D. Put
k=D/(∏d_i), a positive integer. The equation

    1+Σd_i² = k∏d_i

admits the mutation replacing the largest entry c by
the other root c′ of its monic quadratic. Concretely,
c+c′=k∏_(d_i≠c)d_i, where the product omits only the
chosen occurrence, and cc′=1+Σ_(d_i≠c)d_i².
The new entry is a positive integer and the mutation
preserves pairwise coprimality since c′≡−c modulo each
unchanged entry.

## Descent

While at least two entries exceed one, let b be the
second-largest entry and let q be the product of those
before b. At b the quadratic has value

    1+Σ_(i≤n−2)d_i² − (kq−2)b².

If at least two entries before b exceed one, then
kq≥6 and the sum of their squares plus one is at
most 2b²+1. Hence the displayed value is negative.

If exactly one entry before b exceeds one, call it a.
The value is a²+n−2−(ka−2)b². The case ka≤2 is
impossible: the only possibility is a=2 and k=1,
and the defining equation becomes (c−b)²+a²+n−2=0.
For ka=3, a=3 and b≥4 by pairwise coprimality, so the
value is negative. For ka≥4, a<b and n≤4 give
a²+n−2−2b²<0.

If every entry before b is one, the equation is
c²+b²+n−1=kbc. It forces k≥3, and the quadratic
at b is at most n−1−b²<0.

In every case c′<b<c. Reordering and iterating strictly
decreases the sum until at most one entry exceeds one.
The terminal last entry t then divides n because
t²+n=kt. For n=3 this gives k=4. For n=4 it gives
k=4 or 5. Thus k≥4 in both ranks.

## Contradiction with generation

Return to the original tuple, all of whose entries
exceed one. Its largest entry satisfies

    c=kqb−c′ > (kq−1)b ≥ d₁ b.

The last inequality uses q≥d₁ and k≥4. On the other
hand, a basis element of dimension d₁ and its dual
generate the whole ring by simplicity. In their
multiplication graph, some edge must leave the set
of basis elements of dimension at most b. The
dimension of the entire product along that edge is
at most d₁b, so its constituent of dimension c is
at most d₁b. This contradiction proves the claim.

The argument leaves tuples with shared prime factors
between nonunit dimensions. In particular it leaves
the rank-five dimension-60 table, in which dimension
three occurs twice.

## The product of the dimensions cannot divide the total

A stronger necessary condition in ranks four and five
is that the product of the nonunit dimensions does not
divide D. This allows shared factors in the hypotheses.
For rank five one even has D strictly below that product.

In rank four write 2≤a≤b≤c≤ab, using the generation
bound for the last inequality. A convex quadratic in c
attains its maximum over [b,ab] at an endpoint. For
D−2abc the endpoint values are

    a²+1−(2a−2)b²,     1+a²+b²−a²b².

Both are negative for a,b≥2, so D/(abc)<2.
If the ratio is an integer it is therefore 1. But
the equation 1+a²+b²+c²=abc has no positive solution.
If a=1 or 2, the terms in b,c alone already contribute
at least abc. Otherwise mutate the largest entry as
above, keeping k=1. The quadratic at b is negative
when a≥4 or when a=3 and b≥4. The only other case,
a=b=3, has discriminant 5 and no integral root.
Thus the mutation would strictly decrease the sum
until a forbidden case occurs. This excludes ratio 1.

In rank five write 2≤a≤b≤c≤d≤ac. Apply the same
convexity argument to D−abcd on the interval [c,ac].
Its endpoint values are

    1+a²+b²+(2−ab)c²,     1+a²+b²−(a²(b−1)−1)c².

The second is negative since a²(b−1)−1≥3.
The first is negative if ab≥5, and if a=b=2 it
simplifies to 9−2c², which is negative for c≥3.
The one exceptional prefix is a=b=c=2, with
2≤d≤4. Here D=13+d². The even choices violate
divisibility by two and d=3 violates divisibility
by three. Thus D<abcd in every admissible case.

## Bounded pairwise gcds imply a rank-five dimension bound

Write the ordered nonunit dimensions as a≤b≤c≤d, all
at least two. Set Δ=abcd/lcm(a,b,c,d). The total D is
divisible by the lcm, so D/(abcd)≥1/Δ. Simplicity
gives c≤d≤ac. Over this interval, the ratio

    D/(abcd) = (d + (1+a²+b²+c²)/d)/(abc)

is convex in d. At d=c its value is at most
(4+1/c²)/(ab)≤17/(8b). At d=ac it is at most
(1+(3+1/c²)/a²)/b≤29/(16b). Consequently

    b ≤ 17Δ/8.

For each prime, order its four valuations in these
dimensions as u₁≤u₂≤u₃≤u₄. Its valuation in Δ is
u₁+u₂+u₃, while its valuation in the product of the
six pairwise gcds is 3u₁+2u₂+u₃. Thus Δ divides that
product. If all pairwise gcds are at most g, then
a≤b≤17g⁶/8. The generation bounds d_i≤a^i now give
a finite absolute dimension bound for each fixed g.
An unbounded family in rank five would therefore
require unbounded shared factors.

A complementary rank-four restriction comes from
the product of a basis element with its dual. If
g=gcd(a,b)>1 for a≤b≤c, reduction of D modulo g
gives c²≡−1 modulo g. In either dual product for a
or b, the coefficient of c is therefore congruent
to c modulo g, since the unit contributes one and
the other nonunit terms are divisible by g. This
coefficient is positive, so c≤a²−1. More precisely,
if r is the least positive residue of c modulo g,
then cr≤a²−1. The same coefficient restriction
applies after permuting the dimension roles.

## Two distinct nonunit dimensions each need multiplicity at least two

Suppose an integral Frobenius-type fusion ring has
exactly two distinct nonunit dimensions a,b>1,
occurring m,n times, respectively. Their gcd is one:
a common prime would divide all nonunit dimensions
and hence D−1, but Frobenius divisibility would
also make that prime divide D.

For any basis elements X,Y of degrees a,b,
respectively, their product has no unit constituent.
If u,v are the sums of coefficients at the two
degrees, then au+bv=ab. Coprimality gives b∣u and
a∣v, so every such product has all constituents at
one degree. Call the resulting m by n array of
choices the mixed-product array, using products
XY in that order. Commutativity is unnecessary.

For each X, the dual product X*X has a degree-b
constituent. Otherwise its dimension would be
1 modulo a instead of zero. Frobenius reciprocity
gives

    ⟨X*X,Y⟩ = ⟨X,XY⟩,

so every row of the array contains a choice of a.
For each Y, the dual product YY* has a degree-a
constituent by the same dimension argument modulo b.
Frobenius reciprocity gives

    ⟨X,YY*⟩ = ⟨XY,Y⟩,

so each column contains a choice of b. Thus m,n
are both at least two. In particular rank four
cannot have repeated nonunit dimensions: three
equal dimensions already violate Frobenius
divisibility, and a repetition paired with a
singleton violates the array constraint.

In rank five with exactly two distinct nonunit
dimensions, the multiplicities must be two and two.
There are exactly two entries of each choice, so
the choices alternate in the two-by-two array.
Associativity rules this pattern out as follows.

For the unique b-choice (X,Y) in a column, the
column's required coefficient ⟨XY,Y⟩ is positive.
Left multiplication by X has adjoint left
multiplication by X*, so ⟨X*Y,Y⟩ is the same positive
coefficient. The b-choice in the column is unique,
giving X*=X. Both rows occur as such choices.
Likewise, the unique a-choice in each row has
⟨X,XY⟩ positive. Taking adjoints for right
multiplication gives ⟨X,XY*⟩ positive, so Y*=Y.
All basis elements are therefore self-dual and the
ring is commutative.

Label the degree-a basis elements X₁,X₂ and the
degree-b ones Y₁,Y₂ so that the diagonal mixed
products have degree-a constituents. Right
multiplication by Yᵢ is symmetric. Its block on
the degree-a space has only one nonzero column,
so that column has support only on its diagonal.
Consequently XᵢYᵢ=bXᵢ. The off-diagonal mixed
products likewise satisfy XⱼYᵢ=aYᵢ for j≠i,
using the symmetric left-multiplication block on
the degree-b space. By reciprocity Yᵢ² contains
aXⱼ with j≠i. Now

    XᵢYᵢ² = (XᵢYᵢ)Yᵢ = b²Xᵢ.

All coefficients are nonnegative, so the support
of the product XᵢXⱼ on the left must lie in {Xᵢ}.
Applying the same argument with i and j exchanged
puts the support of the same product in {Xⱼ}.
This is impossible because its dimension is a².
Thus rank five needs at least three distinct
nonunit dimensions.

## The complex character of a single dual pair

Every rank-five fusion ring is commutative by
[Palcoux et al., Proposition 8.2](https://arxiv.org/abs/2507.07023).
For a nonpointed rank-five candidate the dimension
restrictions above also imply that there is at most
one non-self-dual pair. Suppose it is X,X*, and
write E,F for the other two nonunit elements.
Set U=X−X* and T=X+X*. The skew-adjoint part of
the rational algebra is the line spanned by U.
For integers e,f,t define

    EU=eU,     FU=fU,     TU=tU.

These scalars are integers because the coefficient
of X in U is one, and multiplication by a
self-dual element preserves the skew line.

The coefficient-of-unit trace τ satisfies τ(U²)=−2.
For any self-dual basis element Z, the coefficient
of Z in U² is τ(ZU²). The coefficients of X and X*
are equal, and their sum is τ(TU²). Applying these
identities gives

    U² = −2·1 − 2eE − 2fF − tT,
    U³ = −qU,     q=t²+2(1+e²+f²)>0.

Over the complex numbers the commutative fusion
algebra is semisimple. Since U is nonzero, a
character χ has χ(U)≠0. The relations force
χ(E)=e, χ(F)=f, χ(T)=t and χ(U)=±i√q.
Thus the two characters detecting U are complex
conjugates, and their formal codegree is

    Σ_Z |χ(Z)|² = 1+e²+f²+(t²+q)/2 = q.

In particular it is an integer even without a
Drinfeld assumption. Character orthogonality
against the positive dimension row gives
1+dim(E)e+dim(F)f+dim(X)t=0. Also the product
χ(X)χ(X*)=(t²+q)/4 is a rational algebraic
integer, so 1+e²+f²+t² is even. These are
additional exact arithmetic conditions on the
only possible non-self-dual dimension pattern.

The codegree q is congruent to 0 or 3 modulo four.
If t is even, the parity condition makes e²+f²
odd, so q is divisible by four. If t is odd,
e²+f² is even and q≡3 modulo four. In a nonpointed
simple ring every nonunit dimension exceeds one.
Then q=3 would give (|t|,e,f)=(1,0,0), and q=4
would give t=0 with exactly one of e,f equal to
±1. Either case forces a nonunit dimension to
be one by orthogonality. Thus q≥7.

For q=7, all three of |t|, |e| and |f| equal one.
Writing the three distinct nonunit dimensions in
increasing order, the largest must be the sum of
the other two plus or minus one by orthogonality.
For q=8, |t|=2 and exactly one of e,f is ±1,
since three is not a sum of two integer squares.
The corresponding self-dual dimension is twice
dim(X) plus or minus one. These two smallest
codegrees therefore permit targeted checks on
dimension tuples without a search over possible
character tables.

## Codegree seven is impossible

Write the three distinct nonunit dimensions as s<m<L
with multiplicities w_s,w_m,w_L, two of which are one
and one of which is two. At codegree seven we have
L=s+m±1. Modulo the gcd of any two distinct dimensions,
the third dimension is therefore ±1. Since this gcd
divides the total dimension, it divides one plus the
multiplicity of that third dimension. It follows that
smL/lcm(s,m,L)≤2·2·3=12, using the product of the
three pairwise gcds as an upper bound.

In particular smL≤12D. On the other hand
D≤1+4L² and L≤2m+1≤5m/2, so

    D/(smL) ≤ (4+1/L²)·(5/2)/s ≤ 85/(8s).

It follows that s≤127. For each s, each multiplicity
pattern and each sign ε, the middle dimension m must
divide 1+w_s s²+w_L(s+ε)² by reducing D modulo m.
This gives a finite exact search without any assumption
about the maximum dimension.

The command below leaves four dimension tuples after
Frobenius divisibility. For each it fixes the repeated
dimensions as the dual pair and exhausts the joint
dimension equations and reciprocity constraints.

    scripts/capped.sh python3 problems/mo-243741/check_small_ranks.py --codegree-seven

The four nonunit tuples are (2,2,3,6), (2,2,6,9),
(2,6,6,7), and (3,7,7,9). None admits a coefficient
tensor. Thus a nonpointed simple rank-five candidate
with a non-self-dual pair must have codegree at least
eight.

## Codegree eight is impossible

Write a for the repeated dimension, y=2a±1 for the
related self-dual dimension, and z for the other.
Set B=1+2a²+y² and k=B/z, an integer by Frobenius
divisibility. The gcds of a,y and of a,z are at most
one and two, respectively, since y≡±1 modulo a.
The gcd of y,z divides B and y. Modulo y one has
2B≡3 because 2a≡±1 modulo y, so this gcd is at most
three. The lcm of a,y,z therefore divides D and is
at least ayz/6. As D=z(z+k), it follows that

    z+k ≥ ay/6,     zk=B,     min(z,k) ≤ 12B/(ay) ≤ 48.

The last estimate follows from
B/(ay)=2a/y+y/a+1/(ay)≤4 for a≥2 and y=2a±1.
If z is the small divisor, a divides z²+2 by
reducing D modulo a. If k is the small divisor,
use kz=B≡2 modulo a and z²≡−2 modulo a to obtain
a∣2(k²+2). Thus in either case the possible values
of a are divisors of an explicitly bounded integer.

    scripts/capped.sh python3 problems/mo-243741/check_small_ranks.py --codegree-eight

The verifier found fourteen dimension tuples passing
Frobenius divisibility. None has a coefficient
tensor with the repeated dimension assigned to a
dual pair. Together with the congruence q≡0,3
modulo four, this raises the lower bound to q≥11.

## Two-term character relations give finite dimension searches

The complementary-divisor argument extends to any
fixed relation ±ux±vy+1=0 with u,v>0. Let z be the
third distinct dimension, and use weights w_x,w_y,w_z
for their multiplicities. Set B=1+w_x x²+w_y y²,
k=B/z, H=v²+w_y, and G=H(u²+w_x).
The relation implies gcd(x,y)=1. Reducing the
total dimension modulo gcd(x,z) and multiplying by
v² shows that this gcd divides H. Similarly
gcd(y,z) divides u²+w_x. Hence D≥xyz/G.

Since D=z(k+w_z z), one gets z+k≥xy/(w_z G)
and min(z,k)≤2w_z G B/(xy). The relation bounds
x/y≤2v/u and y/x≤2u/v, because x,y≥2. Thus the
search can use the integer bound
2w_z G(1+2w_x v+2w_y u) for the smaller divisor.

If z is the small divisor, reduction modulo x
gives x∣v²w_z z²+H. If k is the small divisor,
use v²B≡H and v²w_z z²≡−H modulo x, together with
B=kz, to obtain x∣H(v²k²+w_z H). In either case
factoring the bounded right-hand side gives x,
and the character relation determines y.

For q=11 the parity and sum-of-squares formulas
force the dimension relation between the repeated
degree x and a self-dual degree y of the form
x=2y±1. The possibility |t|=3 with both other
coefficients zero is excluded by orthogonality.
For q=12 the only admissible coefficients have
t=0 and the two self-dual coefficients of
absolute values one and two. Thus x=2y±1
holds between the self-dual degrees and z repeats.

    scripts/capped.sh python3 problems/mo-243741/check_small_ranks.py --two-term-codegree 11
    scripts/capped.sh python3 problems/mo-243741/check_small_ranks.py --two-term-codegree 12

The verifier checked fifteen tuples for q=11 and
seven for q=12, with zero compatible coefficient
tensors in both cases. It reproduces the fourteen
tuples at q=8. This raises the least possible
codegree for a single dual pair to fifteen.

## A finite exhaustive test at any specified codegree

For fixed q, the formula q=t²+2(1+e²+f²) gives a
finite list of integer character coefficients.
A relation with only one nonzero coefficient cannot
hold when all nonunit dimensions are at least two.
Two nonzero coefficients are handled by the preceding
divisor argument. With three nonzero coefficients,
write them in order of increasing dimension as
u,v,w and the corresponding dimensions as s<m<L.
Let w_s,w_m,w_L be the respective multiplicities.

The relation us+vm+wL+1=0 gives
L≤(|u|+|v|+1)m/|w|. The GCD of two dimensions
divides the square of the remaining coefficient
plus the multiplicity of the remaining dimension.
For instance modulo gcd(s,m), wL≡−1, and multiplying
D by w² gives w²D≡w²+w_L. Thus the product of those
three coefficient-square-plus-multiplicity terms,
denoted G, bounds smL/lcm(s,m,L). As D≤5L²,

    s ≤ 5G(|u|+|v|+1)/|w|.

For each s in the resulting range, reduce w²D
modulo m. The middle dimension divides

    w²(1+w_s s²)+w_L(1+us)².

After factoring that positive integer, the linear
relation fixes L from each candidate m. This gives
an exhaustive search for any given q, with no bound
assumed on the total dimension. The verifier applies
the parity condition before enumerating signs and
multiplicities, and checks all coefficient tensors
for each surviving dimension tuple.

    scripts/capped.sh python3 problems/mo-243741/check_small_ranks.py --codegree 15
    scripts/capped.sh python3 problems/mo-243741/check_small_ranks.py --codegree 16

The checks at q=15 and q=16 returned one and thirteen
Frobenius-divisible tuples, respectively. Neither
returned any coefficient tensor.

The same capped run checked every q from 19 through
36 and again found no compatible tensor. Together
with the preceding exclusions and congruence
q≡0,3 modulo four, this gives q≥39 for a single
dual pair. The argument does not bound q from above.

## The rational-formal-codegree case satisfies the dimension bound

In the commutative based ring, the character matrix
has orthogonal rows. Normalizing the row of χ by
the square root of its formal codegree fχ makes
the matrix unitary. Each character sends the unit
to one, so the squared norm of the unit column
gives Σχ 1/fχ=1. Each fχ is an algebraic integer:
it is the value of χ on the integral ring element
Σ_b bb*. Hence rational formal codegrees are
positive integers. The dimension character has
formal codegree D. Every eigenvalue χ(b) of
multiplication by b has absolute value at most
dim(b), so D is the largest formal codegree.

The reciprocal-sum enumeration uses a positive
rational remainder R after the already chosen
denominators. With k>1 denominators left and
nondecreasing order, the next denominator is
strictly greater than 1/R and at most k/R.
The last denominator is forced to be exactly
1/R. This exhausts the possible multisets.
The largest possible totals for ranks three,
four and five are 6, 42 and 1806, respectively.

    scripts/capped.sh python3 problems/mo-243741/check_small_ranks.py --rational-codegrees

The verifier enumerates the dimension tuples with
total in the resulting lists. At ranks three,
four and five there are 0, 1 and 11 nonpointed
Frobenius-divisible tuples, respectively. Their
only associative table is the simple rank-five
one of total dimension 60. Rank two has no
nonpointed Frobenius-type case since its only
nonunit dimension d would divide d²+1. Pointed
rings of rank at most five have total dimension
at most five. Thus the rational-codegree case
needs no additional assumption of divisibility
of the total dimension by the codegrees.

For a nonpointed rank-five counterexample with
one non-self-dual pair, its other two characters
besides the dimension character and the complex
pair would therefore need irrational codegrees.
In fact they must be quadratic conjugates.
The rational idempotent −U²/q selects exactly
the complex pair, and the dimension idempotent
D⁻¹Σ_b dim(b)b is also rational. Their complement
is a two-dimensional commutative rational
semisimple algebra. If it splits over Q, both
remaining characters have rational values and
codegrees. Otherwise it is a quadratic field,
whose two characters are conjugates. Its
codegrees cannot both be rational by the
exhaustion just proved.

## A lattice obstruction for the quadratic codegree pair

Use the single-dual-pair notation, with a=dim(X),
b=dim(E), and c=dim(F). Let F₁,F₂ be the two
irrational real codegrees and let their character
field be Q(√δ), with δ a squarefree positive integer
greater than one. Set

    g = gcd(2a−t, b−e, c−f),
    w = 1−1/D−2/q = 1/F₁+1/F₂.

Then g divides both D and q, and necessarily

    4g² ≥ δq(1−2/D−2/q).

In particular, with D≥17 and q≥39, one must have
g≥5. This excludes every dimension and character
row for which the three indicated differences
have only a small common divisor.

To see the lattice constraint, use the symmetric
coordinate lattice on row vectors (x₀,x₁,x₁,x₂,x₃).
Its Gram matrix in the four coordinates is
diag(1,2,1,1). The two remaining character rows
are orthogonal to the dimension row and the real
part of the nonreal row. In the four coordinates
these orthogonality functionals are

    (1,2a,b,c),    (1,t,e,f).

Their common integral kernel W is a rank-two
lattice. The image of the two functionals on the
ambient lattice has index g in ℤ², by subtracting
the rows and using their common first entry one.
The normal vectors for the functionals are
orthogonal and have squared lengths D and q/2.
The projection of the ambient lattice to their
span thus has squared covolume g²/(Dq/2).
Dividing the ambient Gram determinant two
by this squared covolume gives det(W)=Dq/g².
Also g∣D by the orthogonality equation
1+at+be+cf=0, since the second functional reduces
to the first modulo g. Substitution in the formula
for q gives q≡2D modulo g.

Let the two real character rows be R,S, conjugate
over Q(√δ). Then R+S and (R−S)/√δ are both integral
vectors in W: the coordinates of the rows are
quadratic algebraic integers, whose trace and
conjugate difference divided by √δ are integers.
They span a sublattice of index I≥1. Orthogonality
of R,S gives the squared covolume of that sublattice
as 4F₁F₂/δ. Consequently

    4F₁F₂/δ = I² Dq/g².

Finally, if F is the larger of F₁,F₂ then
2/w≤F≤D and F₁F₂=F²/(wF−1). This expression is
nondecreasing for F≥2/w, so F₁F₂≤D²/(wD−1).
Combining this upper bound with I≥1 yields the
claimed inequality.

## An exact discriminant test for the quadratic pair

In the preceding notation, g² divides q+2D.
Indeed subtract the real part R₀ of the complex row
from the dimension row d. Since d and R₀ are
orthogonal, the squared norm of the difference
is D+q/2. Twice that squared norm is

    (2a−t)² + 2(b−e)² + 2(c−f)² = q+2D.

Therefore the quantities A=Dq/g² and
B=(Dq−q−2D)/g² are integers. Put M=δI² in the
lattice identity, with I the sublattice index.
The norm and trace of the two irrational codegrees
are then MA/4 and MB/4, respectively. These are
integers. Their discriminant is M(MB²−16A)/16.
Since the difference of the two codegrees is an
integer multiple of √δ, the positive integer
MB²−16A must be a perfect square. This follows
by dividing the discriminant by M/16, since a
rational square that is integral has an integral
square root.

The prior inequality gives the explicit bound
M≤4g²/(q(1−2/D−2/q)). Thus the verifier can test
every possible nonsquare factor M for a dimension
and character row without taking numerical square
roots or enumerating quadratic fields. The
`--quadratic-filter` flag applies the necessary
condition before testing fusion coefficients.

The capped run through q=44 left no dimension rows
after this filter, including at the newly checked
values 39, 40, 43 and 44. The longer sweep timed
out while checking 47, so that value remains open.
The lower bound for a single dual pair is now 47.

The quadratic filter now applies the necessary
congruences before factoring the middle-degree
polynomial. The actual gcd g divides q and satisfies
34g²≥15q−34 by δ≥2 and D≥17. For every candidate g
in that finite divisor list, the dimensions must
satisfy w_i d_i≡c_i modulo g, where w_i is their
multiplicity and c_i their coefficient in the
character relation. The verifier applies the
smallest-degree congruence before factorization and
checks the other two against the same divisor.

The pruned run completed the checks through q=60
for all possible residues 0 and 3 modulo four.
At q=48 the dimensions (1,2,3,3,23) survived the
quadratic filter, but there was no compatible
coefficient tensor with the two degree-three elements
as the dual pair. Every other newly checked codegree
had no dimension tuple after the filter. The lower
bound for a single dual pair is therefore q≥63.

The next exact run checked q=63, 64, 67, and 68 with
`--quadratic-filter`. Each completed with zero dimension
tuples. These were all remaining values through 68 in the
necessary residue classes 0 and 3 modulo four. Thus a
rank-five counterexample with a single dual pair must now
have q≥71. The argument still leaves arbitrarily large
codegrees.

The next exact run checked q=71, 72, 75 and 76.
Only q=72 survived the dimension filter, with dimensions
(1,3,3,4,35), total dimension 1260, and the degree-three
dual pair. The coefficient search found no compatible
tensor. The other three codegrees had no dimension
tuples. The resulting lower bound is q≥79.

The two-term search now discards the direct branch
before factoring if the proposed zero-coefficient
dimension cannot satisfy the gcd congruence. It also
keeps only representations in which the trial divisor
is the smaller member of the pair. Every solution
still appears in the branch corresponding to its
smaller divisor, and the two terms may coincide.
