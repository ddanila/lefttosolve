# A350714 · Limits of a polynomial construction

[Sun's question](https://mathoverflow.net/questions/415268) asks whether
every nonnegative rational is a fourth power plus a cube plus a square
of nonnegative rationals. The [OEIS statement](https://oeis.org/A350714)
clears denominators. A possible first step would be a uniform signed
rational point on $Z^2=Y^3+n-X^4$, followed by a separate argument for
the signs. Here $Y$ is the negative of the cube variable in the question.

**Obstruction.** Suppose $X,Y,Z\in\mathbb Q[t]$ and
$X^4+Z^2-Y^3$ is nonconstant linear in $t$. Then
$D=\max(4\deg X,3\deg Y,2\deg Z)\ge12$. Moreover if $D=12$ then
$\deg X\ge2$. This paper argument concerns polynomial formulas only.

The leading coefficients of the fourth power and square cannot cancel
each other over the reals. Hence $D=3\deg Y$ and equals either
$4\deg X$ or $2\deg Z$. In particular $D$ is a positive multiple of six.
In both cases to exclude ($D=6$, or $D=12$ with $\deg X\le1$), the
leading coefficients of $Y,Z$ are $h^2,h^3$ for a nonzero rational $h$
given by their ratio (coefficient of $Z$ divided by coefficient of $Y$).

## Degree six

Use the affine parameter $s=ht+c$ to remove the linear term in $Y$.
Then $Y=s^2+u$, $X=as+b$, and $Z=s^3+vs+w$ since the coefficient of
$s^5$ must vanish. Matching degrees four, three and two gives
$$
2v=3u-a^4,\qquad w=-2a^3 b,\qquad
3(u+a^4)^2=4a^8+24a^2b^2.
$$
If $a=0$ then $u=v=w=0$, leaving a constant. Otherwise divide through
by $a^8$ to get $3U^2-24B^2=4$ with $U=(u+a^4)/a^4$ and $B=b/a^3$.
Clearing denominators gives $3p^2-24q^2=4r^2$ in coprime integers.
First $3\mid r$. After division by three, $p^2+q^2\equiv0\pmod3$,
so both are multiples of three too, a contradiction.

## Degree twelve with affine or constant X

Keep the parameter unscaled, translate it to kill the cubic term in $Y$,
and divide the identity by $h^6$. Then, calling the normalized polynomials
$Y,Z$ again, we require
$$
Z^2-Y^3+\lambda(as+b)^4
$$
to be linear, where $\lambda=h^{-6}>0$. Write
$A=s^2+d$ and $Y=A^2+es+f$. Matching terms of degrees twelve through
six forces
$$
Z=A^3+\tfrac32 A(es+f)+\tfrac38 e^2.
$$
Indeed this is the polynomial part of the expansion of $Y^{3/2}$ at
infinity with positive leading term. Equivalently, its square agrees
with $Y^3$ through degree six, and changing any coefficient would
introduce a discrepancy of degree at least six.

The degree-five coefficient of $Z^2-Y^3$ is $-3ef/2$, so $ef=0$.
If $e=0$ then $Y,Z$ are even. The cubic coefficient forces $a^3b=0$,
making the entire expression even. Otherwise $f=0$, and expansion gives
$$
Z^2-Y^3=\tfrac34 e^2 d A^2+\tfrac98 e^3 s A-e^3s^3+\tfrac9{64}e^4.
$$
The quadratic coefficient of the full expression is
$\tfrac32 e^2 d^2+6\lambda a^2 b^2$. Vanishing forces $d=0$,
then the quartic coefficient forces $a=0$, leaving the nonzero cubic
coefficient $e^3/8$.

This leaves higher degrees, rational functions with denominators and
pointwise constructions open. It gives no counterexample to A350714.
