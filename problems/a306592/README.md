# A306592 over residue rings

[Sun's problem](https://oeis.org/A306592) asks for [exact representations](https://github.com/lefttosolve2/open-math-agents/blob/56d976e198a1da164612500acb4b3e49e9341e88/statements/oeis-a306592.lean)
using squares of generalized pentagonal numbers $P(k)=k(3k-1)/2$.

For each $n$ choose $e=1$ if $n$ is 0 or 2 modulo 8, and $e=0$ otherwise.
For every positive modulus $m$ there are nonnegative indices $a,b,c$ with

$$P(a)^2+2P(b)^2+3P(c)^2+4P(e)^2+5P(0)^2 \equiv n \pmod m.$$

The indices can depend on $m$. There is no bound here that turns the congruence into equality.
The first three terms alone miss 10 modulo 16, as one sees by testing squares 0, 1, 4 and 9.

## Prime fields checked in Lean

[Local.lean](Local.lean) proves PentLocal.prime_cover. For every prime $p\ge5$,
write $F(x)=(x^2-1)^2$. Every field element is $F(x)+2F(y)+3F(z)$
with $x(x^2-1)\ne0$.

Let $A$ be the image of $F$ and count nonzero preimages of each value by $t$.
Negation pairs them, so $t$ is even and $6t\le t^2+8$.
The sum of $t^2$ counts collisions. At most $2(p-1)$ have $x^2=y^2$.
The rest satisfy $x^2+y^2=2$ and $x\ne1$. Their slope $s=(y-1)/(x-1)$
determines the point since $(1+s^2)(x-1)=-2(1+s)$.
A zero coefficient would force $s=-1$ and $2=0$. Thus there are at most
$p$ more collisions. Summing gives $8|A|\ge3p-4$.

Requiring a regular first input loses at most the values 0 and 1.
Two applications of Cauchy–Davenport give at least $\min(p,3|A|-4)$
sums, enough for $p\ge44$. Lean checks the small primes separately.

## Lifting argument on paper

For $p\ge5$ use the theorem with target $576(n-4e^2)$.
The derivative $4x(x^2-1)$ is a unit. Adding a suitable multiple of $p^j$
to $x$ corrects the next digit modulo $p^{j+1}$. Invert 6 to recover
indices using $24P(k)=(6k-1)^2-1$.

For 2 and 3, $P(2s)=6s^2-s$ permutes residues at every prime power.
It reduces to negation at the prime and has unit derivative, so each
solution lifts uniquely. It suffices to realize $n-4e^2$ by $X^2+2Y^2+3Z^2$.

* Modulo 3 take $(X,Y)=(1,1),(1,0),(0,1)$ for residues 0, 1, 2 and set
  $Z=0$. Lift a nonzero coordinate by the same derivative argument.
* Modulo 8 the shifted residues 1, 3, 4, 5, 6, 7 have respective triples
  $(1,0,0),(0,0,1),(1,0,1),(1,0,2),(1,1,1),(2,0,1)$.
  For $j\ge3$ adding $2^{j-1}$ to an odd coordinate among $X,Z$ flips
  bit $j$ without changing lower bits. This lifts to every higher power.

Finally combine the indices by the Chinese remainder theorem, taking
nonnegative representatives. For a factor $2^j$ match indices modulo
$2^{j+1}$ to allow for division by two in $P$.
