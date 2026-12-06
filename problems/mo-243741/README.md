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

## Repeated odd dimensions in rank four

Suppose the three nonunit dimensions are a,a,b with
a odd and both values greater than one. Frobenius
divisibility gives gcd(a,b)=1 since any common prime
would divide D and also divide D−1. Also b divides
2a²+1, so b is odd. It follows that ab divides D
and the quotient is even. Put D/(ab)=2l. Then

    2a²+b²+1 = 2lab.

The mutations a↦lb−a and b↦2la−b preserve the equation
and positive integrality. The value l=1 is impossible
by completing the square in b. For l≥2, while a,b>1,
mutate the larger of a,b. The defining quadratic in
that variable evaluated at the smaller s is
(3−2l)s²+1<0, so the new entry is strictly smaller
than s. Descent reaches a=1 or b=1. If a=1, then
b divides 3 and b=1 or 3 both give l=2. If b=1,
then a divides 1 after dividing the equation by two,
so a=1 and again l=2.

If a<b, the other b-root b′=4a−b satisfies 0<b′<a,
and bb′=2a²+1. In the product of a basis element
of dimension a with its dual, the coefficient of
the basis element of dimension b is congruent to
b modulo a, hence at least a−b′. This yields

    a²−1 ≥ b(a−b′) = ab−2a²−1,

which implies b≤3a. But b=4a−b′>3a. Thus the
repeated odd dimension cannot be the smaller one.

If b<a, the other a-root a′=2b−a satisfies
aa′=(b²+1)/2 and 0<a′<b/2. The unique basis
element of dimension b is self-dual. In its square,
let v be the sum of the coefficients at the two
basis elements of dimension a. Reducing the
dimension equation modulo b gives av≡−1,
so v≡2a≡−2a′ modulo b. The bound
0≤v≤(b²−1)/a<b then gives v=b−2a′, which is odd.
If the two basis elements of dimension a were
dual to one another, their coefficients in the
self-dual square would be equal, giving even v.
Therefore both are self-dual in this remaining case.
