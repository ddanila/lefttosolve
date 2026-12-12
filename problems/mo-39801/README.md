# MO 39801 · Local points on the matching cubic

[Question](https://mathoverflow.net/questions/39801) · [R1.H1](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-39801.R1.lean)

Desk note 1440950 records numerical tests at 2 and 3 and a special case
modulo 9. The following argument covers every completion. It is a paper
argument only. Finding a rational point remains open here.

Write $t=\sqrt D$ and $F_u(x,y)$ for the coefficient of $t$ in
$u(x+yt)^3$. For every place of $\mathbb Q$, the two forms represent
a common nonzero value locally. This does not require independence.
Over the reals each form takes a nonzero value on at least one axis,
and scaling gives any real value.

## Normalization at a finite prime

Put $R=\mathcal O_K\otimes\mathbb Z_p$ for $K=\mathbb Q(t)$.
The full ring of integers hypothesis gives the basis $1,t$. The ring
$R$ is a DVR or a product of two DVRs. Choose a generator $g$ of $IR$,
nonzero in each field factor. Then $u/g^3$ is a unit since $I^3=(u)$,
and replacing $u$ by this unit preserves the value set over $\mathbb Q_p$
by an invertible change of argument. Its norm is a unit cube since
$N(u)=N(I)^3$ by positivity and ideal norms. Normalize $v$ separately.

## When the norm kernel has at most three elements

Consider the norm on unit groups modulo cubes. If either normalized
generator is a cube, its form represents every sufficiently small
$p$-adic number. Indeed, after absorbing the cube the form at $(1,y)$
is $3y+Dy^3$, with nonzero derivative at zero over $\mathbb Q_p$.
Scale a nonzero axis value of the other form by a sufficiently high
power of $p^3$.

Otherwise, in a kernel of size at most three, the classes coincide or
are inverses. In the first case the value sets coincide. In the second,
$v$ differs from $\bar u$ by a cube since $u\bar u$ is a cube.
Replacing the argument by its negative conjugate preserves the
coefficient of $t$ when conjugating the generator. Again the sets coincide.

Here are the kernel bounds.

* For $p\ne3$, cubing is bijective on principal units by Hensel's lemma.
  In a field factor the residue units are cyclic, giving at most three
  classes. In the split case the norm is multiplication, so its kernel
  modulo cubes is one copy of the base unit group modulo cubes.
* For $p=3$ unramified, the residue units have order prime to three.
  Thus the quotient is represented by $1+3R$, whose cubes are $1+9R$
  since $(1+3x)^3=1+9(x+3x^2+3x^3)$ and the polynomial inside
  parentheses lifts every residue by Hensel. The quotient has size nine
  by the rank of $R$, and the base quotient has size three by the same
  argument. Norm is surjective modulo cubes since it squares scalars.

## Ramified at three

Write $D=3c$, $3\nmid c$, and $u=a+bt$, $v=A+Bt$ with $a,A$ units.
Both norms are 1 modulo 9 since they are unit cubes congruent to 1
modulo 3. If both $b,B$ are units then
$a^2\equiv A^2\equiv 1+3c\pmod 9$. Thus $a/A\equiv\pm1\pmod9$,
a cube in $\mathbb Z_3^\times$ by the scalar lifting argument above.
Take $x=z=0$, $y=1$ and $w^3=a/A$ to match the value $Da$.

Otherwise interchange the forms if needed so $3\mid b$. Solve
$$
F_u(1,y)/3=b/3+ay+Db y^2+ca y^3=cA w^3=F_v(0,w)/3.
$$
Choose $w$ among $1,-1,3$ so the equality holds modulo 3 at $y=0$.
The derivative there is $a$, a unit. Hensel lifts $y$, and the chosen
right side is nonzero.

Consequently even a search for a modulus excluding primitive solutions
cannot succeed. Scale each local tuple for the original forms to make it
integral with a unit coordinate, then combine the residues prime power
by prime power using CRT. This gives no global height bound or rational
point.
