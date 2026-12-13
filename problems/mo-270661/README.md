# Four consecutive integers with small squarefree parts

[MathOverflow 270661](https://mathoverflow.net/questions/270661) asks for
arbitrarily large starts $n$ such that the squarefree parts of all four
integers $n$ through $n+3$ are strictly below $\sqrt n$.

The [reduction](../../reductions/mo-270661.R3.lean) and
[divisibility lemma](../../proofs/mo-270661.R3.H1.lean) give an infinite
sequence of qualifying triples. The fourth term remains open.

## A Pell family

Start at $(x,y)=(27,11)$ and replace it by $(5x+12y,2x+5y)$.
This preserves $x^2-6y^2=3$ and keeps $x$ odd. Put $u=(x-1)/2$.
The three successive integers are

$$
n=2(2u-1)(u+1)^2,\qquad
n+1=(6u+3)y^2,\qquad
n+2=2(2u+3)u^2.
$$

The first start is 9800. The squarefree part of $ab^2$ divides $a$
for positive $a,b$. Each core is therefore at most $6u+3$, and
$(6u+3)^2<n$ for $u\ge13$. Compare the stronger cube-root bound for
triples in [A254625](https://oeis.org/A254625).

## The open gap question

Let $t$ enumerate **all** triple starts in increasing order, as in
[A260212](https://oeis.org/A260212). H2 asks whether $t(k+1)=t(k)+1$
for arbitrarily large $k$. Restricting $t$ to the Pell family would
lose possible solutions.

Every quadruple gives adjacent triple starts. Conversely the second
triple only gives $\operatorname{core}(n+3)^2\le n$. Equality forces
the core to divide both $n$ and $n+3$, hence to divide 3. This rules
out equality for $n>9$. The reduction proves both implications.
