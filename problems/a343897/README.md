# A343897 · Why finitely many affine formulas cannot work

[Sun's conjecture](https://oeis.org/A343897) asks for positive integers
with $2x+y+z=n$ making
$F=16x^2y^2+19y^2z^2+29z^2x^2$ a square. The open tail in
`oeis-a343897.R1.H2.R1.H2` starts above 400.
[PR #219857](https://github.com/lefttosolve2/open-math-agents/pull/219857)
studies a Pell family. The argument here concerns any fixed finite list
of rational affine triples in the perimeter, even with arbitrary rules
for choosing between them.

**Claim.** Such a list misses a positive proportion of integers.
In particular, splitting into finitely many residue classes and giving
one affine triple for each class cannot settle the tail.

Discard triples valid only finitely often. Then the perimeter equality
holds identically. If the three forms are proportional, every positive
integral output is an integer multiple of one primitive positive triple
(by Bézout). Its perimeter is divisible by a fixed integer at least four.
Take $M$ to be the product of those primitive perimeters, or one for an
empty product. All proportional triples fail on $n=1\pmod M$.

## Nonproportional triples give nonsquare polynomials

Homogenize the three affine forms to rational binary linear forms
$X,Y,Z$. Suppose $F$ were a polynomial square over the rationals.
Its homogenization would also be a square, padding the square root
to degree two. At a nonzero rational point of $X=0$, the value is
$19Y^2Z^2$. Thus $X$ is proportional to $Y$ or $Z$. Likewise at
$Y=0$ the value $29Z^2X^2$ forces $Y$ proportional to $Z$ or $X$.
Unless all three are proportional, this gives $Y=cX$ with $c\ne0$
and $Z$ independent of $X$. Now
$$
F=X^2(16c^2 X^2+(19c^2+29)Z^2).
$$
The quadratic in parentheses has rank two in coordinates $X,Z$,
so cannot be a linear square. This contradiction includes the case
where a form is constant before homogenizing.

## Sparse square values

For a fixed nonproportional triple, $F(n)$ has degree two or four
with positive leading coefficient, since its terms are positive
multiples of squares and at least one form varies. Expanding the
positive square root at infinity gives
$\sqrt{F(n)}=Q(n)+O(1/n)$ with $Q$ a real polynomial of degree at
most two. This follows by Taylor expansion of the normalized square
root in $1/n$ through degree two.

In any interval of length $N^{1/7}$ inside $[N,2N]$, take four
distinct integer inputs with integral square roots. The determinant
with rows $(1,n,n^2,\sqrt{F(n)})$ is integral. Subtracting $Q$
from the last column leaves entries $O(1/N)$ there. Each cofactor
is a Vandermonde product of three differences, hence at most
$N^{3/7}$ in absolute value. The determinant therefore vanishes
for sufficiently large $N$.

If there were five such inputs, the rational quadratic interpolating
the first three roots would fit both others. Its square and $F$ would
agree at five points and have degree at most four, contradicting the
nonsquare result. Thus each interval has at most four hits, giving
$O(N^{6/7})$ hits on $[N,2N]$. A finite union still has density zero.
Consequently almost all integers in the progression above are missed.

This rules out a witness strategy. It gives no counterexample to the
conjecture and leaves open constructions with varying ratios or
nonlinear dependence on the perimeter.
