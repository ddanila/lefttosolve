# Polynomial constructions for MO 336352

No finite list of polynomial witness formulas on affine progressions
can cover every positive multiple of six. A polynomial formula here
assigns polynomials a(t), b(t), c(t) with real coefficients to an input
n(t) = rt+s with r nonzero. It must give positive integer coordinates
and satisfy the equation on its intended inputs.

Suppose a formula works for infinitely many values of t. Equality at
infinitely many values gives a polynomial identity. If all three
coordinates are nonconstant, the term 4abc has strictly greater degree
than each other term on the right, and has degree at least three. The
left side has degree two.

If exactly two coordinates are nonconstant, the fixed coordinate is
a positive integer and the equation factors as follows.
```text
a fixed: ((4a−1)c−1)((4a−1)b−a) = (4a−1)n²+a
b fixed: c((4b−1)a−b)            = n²+b
c fixed: (4ca−c−1)(4b−1)         = 4n²+c+1
```
In each case the two factors on the left are nonconstant and the
right-hand side is a quadratic in t. Thus each factor has degree one
and a real root, whereas the right-hand side is strictly positive
for every real t.

Consequently any formula with infinitely many successful inputs has
two fixed coordinates. For any positive integer choices of those two
coordinates, the equation is n² = D x − r₀ in the remaining coordinate x,
where 0 < r₀ < D. The respective (D,r₀) pairs are
```text
(a,b) fixed: (4ab−a−b, b)
(a,c) fixed: (4ac−c−1, ac)
(b,c) fixed: (4bc−c, bc+b)
```
If D divides n then it divides n², which would force D to divide r₀.
The [Lean file](BoundedCoordinates.lean) checks the exclusions for
all three choices. Taking multiples of six times the product of the
coefficients D defeats every member of any finite list with infinitely
many successful inputs. The remaining members contribute only
finitely many exceptions.

The degree argument is written in prose. The obstruction leaves the
original question of unrestricted existence open.
[Original problem](https://mathoverflow.net/questions/336352/diophantine-equation-n2-c4ab-a-b-b)

## Rational-function constructions

The same obstruction applies to a finite list of rational-function
formulas on affine progressions, even with real coefficients.

Suppose a real rational function R = P/Q, with numerator and denominator
degrees bounded by p and q, takes integer values yᵢ at infinitely many
distinct integer parameters tᵢ. Choose p+q+1 of these parameters.
The relations P(tᵢ) = yᵢ Q(tᵢ) form a homogeneous linear system
with rational coefficients and a nonzero real solution. Gaussian
elimination gives a nonzero solution (P₀,Q₀) over the rationals
in the same degree bounds. If Q₀ were zero, then P₀ would have more
than p distinct roots and would also be zero. The polynomial
P Q₀−P₀ Q has degree at most p+q and vanishes at all chosen parameters,
so R = P₀/Q₀ as a rational function.

Divide P₀ by Q₀ over the rationals to write R = U+V/Q₀ with
deg V < deg Q₀ if the remainder V is nonzero. There is a fixed positive
integer D such that D U has integer coefficients. At every successful
integer parameter, R(t)−U(t) belongs to (1/D)ℤ. But V(t)/Q₀(t)
tends to zero as |t| grows. At sufficiently large successful parameters
it has absolute value less than 1/D and must vanish. Infinitely many
such parameters force V to be identically zero.

Apply this argument separately to each of the three coordinates of a
formula with infinitely many successful inputs. Each coordinate is a
polynomial, so the preceding result on finite families applies.
This extension is also given as a mathematical argument in prose.
