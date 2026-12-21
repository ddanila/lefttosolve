# A rigidity theorem for integer ancestors and a modular obstruction

[The finite search](Words.md) forces constant rises for caps through
251,000. Here is a reduction for removing the cutoff. The missing step
concerns infinite sequences whose finite prefixes all pass modular tests.
Even a successful reduction would still leave the unrestricted problem
of handling large jumps or repeated congruence blocks.

## Reversing the rise sequence

Let $e$ be the final rise, and let $d_0,d_1,\ldots$ list the preceding
rises, nearest first. All are integers between $1$ and $J$. Put
$A_0=0$ and $A_{k+1}=A_k+d_k$. An ancestor path satisfies

$$
 x_0=-e,\qquad A_{k+1}x_k=x_{k+1}(A_k-x_{k+1}).
$$

These are exactly the equations of the modular test, with heights
$-A_k$. A rational path is integral by induction since each new value
solves a monic quadratic with integer coefficients.

**Theorem.** On any infinite integer path, $d_{k+1}=d_k$ for all
$k\ge J^2$. No common square class is required.
[Ancestors263.constantTail](Ancestors.lean) gives the Lean proof.

For $k\ge1$ put $y_k=x_k/A_k$. Then
$$
 y_{k+1}-y_k=\frac{x_{k+1}^2}{A_k A_{k+1}}\ge y_{k+1}^2.
$$
A positive value would force all subsequent increments to exceed a
fixed positive lower bound, while $y_k\le1/4$. Thus $x_k\le0$.
Zero would propagate back to $x_0$, so $z_k=-x_k$ is positive.
Now
$$
 A_{k+1}(z_k-z_{k+1})=z_{k+1}(z_{k+1}-d_k).
$$
A first value $z_{k+1}>J$ would require $z_k>z_{k+1}$. Hence all
$z_k\le J$. For $k\ge J^2$ the right side has absolute value at
most $J^2<A_{k+1}$. Integrality forces $z_k=z_{k+1}=d_k$.

## What would suffice

Fix $J$ and a desired constant run length $R$. If there are arbitrarily
long words with no such run and no modular exclusion on any contiguous
subword, reverse them. The resulting tree is finitely branching and
closed under taking prefixes. An infinite branch would have no constant
run of length $R$. It would suffice to prove that some infinite branch
of this tree has rational ancestors of every depth at its terminal rise.
The tree of those ancestors branches at most twice, so it too would
have an infinite path, contradicting the theorem. Equivalently, one can
try to rule out the infinite branch directly using several overlapping
modular tests. Once the tree is finite, the CRT construction in Words.md
applies for that $J,R$.

## Why a single finite word does not suffice

The size-200 search retained the chronological word
$(16384,16384,16384,1089)=(128^2,128^2,128^2,33^2)$.
Divide by 16384, so the three preceding rises are 1 and the terminal
target is $-1089/16384$. Set $z=4(x_3-1)$. Substituting backwards gives
$x_2=(16-z^2)/48$ and $x_1=(16-z^2)(32+z^2)/4608$. Since $x_0=-x_1^2$,
the equation becomes

$$
 ((16-z^2)(32+z^2))^2-1089\cdot1296
 =((z-3)^2+17)((z+3)^2+17)(z^2+50)(z^2-34)=0.
$$

Lean verifies the [factorization and modular root](Ancestors.lean). There is [no rational root](Reflection.lean). Yet for every prime $p>3$ at least one of $-17,-50,34$
is a square modulo $p$. Their product is $170^2$, so either one
vanishes or the three quadratic characters multiply to 1. Thus the
word admits a path at every prime where the denominators are units.
Prepending another 16384 gives a rootless test at 73, independently
[checked by forward enumeration](test_words.py) and by the Lean kernel
in [Reflection263.extended](Reflection.lean). This example explains
why the infinite-branch condition matters.
