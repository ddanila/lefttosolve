# A fourth-power obstruction at repeated primes

**Computer-assisted paper result for review.** Under the
[nonmonic reduction](Nonmonic.md), late heights after adjacent gcd
normalization are an irreducible integer cubic $F$ with coefficients
$A,B,C,D$ in descending order. Write $I$ for the resultant invariant.
We remove the valuation cutoff completely for these additional $A$:

$$9,16,25,48,49,63,75,81,99,169,243,289,361.$$

There are no size bounds on the other coefficients here. In the
187-value campaign this leaves 43 leading coefficients with unresolved
exponent families. No unrestricted irrationality claim is made.

## A sharper condition at 2

If $A$ is odd, **$I\equiv5\pmod8$**. In the depressed monic cubic
$x^3+ux+v$ the two coefficients have odd denominators. By the previous
unit-cycle check $I\bmod8$ is 3, 5 or 7. As
$I/A^4=(u+1)^2(4u+1)+27v^2$, the parities of $u,v$ coincide.
Even coefficients give 1 or 5. If both are odd, reduction modulo 2 is
irreducible. At a root $x$, the [first backward square](CubicObstruction.md)
requires
$$S=(u+1)^2-9vx-3(u+1)x^2$$
to be a square in the cubic field. A square root in the power basis
has odd common denominator. Otherwise clear the minimal power of 2
and reduce to a nonzero element squaring to zero in a field. But no
square of $a+bx+cx^2$ equals $S$ modulo 4 for odd $u,v$.
This last finite check is in Lean. An extra check modulo 8 on even
coefficients is diagnostic only.

## The local root configuration

Let $p^e\parallel A$ with $e\ge2$, $3\nmid e$, and
$k=v_p(I)>4e+3$. Use the valuation normalized by $v_p(p)=1$ in a
splitting field over $\mathbb Q_p$. It is Galois invariant by
[uniqueness of extension over complete fields](https://math.stanford.edu/~conrad/154Page/handouts/ostrowski.pdf#page=10).
For the three roots, the product identity gives
$$k=4e+\sum_{i<j}v_p(1-(x_i-x_j)^2).$$
The pair factors are nonzero by irreducibility over the rationals.

First suppose all differences are integral. The roots have the same
negative valuation, since otherwise all are integral and all coefficients
are divisible by $p$. Their common valuation is $-e/3$ by the constant
term, which must be a unit since each nonconstant coefficient then has
positive valuation. For $p\ne3$ the average of the roots is rational
over $\mathbb Q_p$ and differs from each by an integral element,
contradicting $3\nmid e$. For $p=3$ some pair contributes more than
one in the sum. Draw an arrow $x\to y$ if $v_3(y-x-1)>1$.
There is an arrow, no opposite pair and no directed triangle
(the three differences would sum to 3 up to terms of valuation greater
than one). An automorphism group of this directed graph fixes a vertex:
a transitive action on three vertices would contain a 3-cycle.
That root belongs to $\mathbb Q_3$, again impossible.

Consequently exactly one pair has integral difference, since some pair
must contribute positively. The other root is distant from both.
Orient this pair $\alpha,\beta$ and call the third root $\gamma$. Put
$$d=\beta-\alpha,\quad L=\beta-\gamma,\quad
v_p(L)=-j<0,\quad h=v_p(1-d^2)=k-4e+4j.$$
Write $b=v_p(2)$. We can choose the orientation with
$v_p(d-1)=h-b$, and it is unique since $h>3$.
The Galois group therefore fixes all three roots. In particular $j$ and
$h$ are integers. Also $p\mid B$ by the earlier small-prime and
resultant tests. The close roots must be nonintegral, since otherwise
the lone distant root would have valuation $-e$ and $B$ would be a unit.
Let their valuation be $-a$, $a\ge1$, and let $c=\max(0,-v_p(\gamma))$.
Then $2a+c=e$. Indeed the minimum coefficient valuation of a product
is additive, by scaling each factor to have nonzero reduction and
multiplying over the residue field. Apply this to the primitive cubic.
Since $3\nmid e$, $a\ne c$ and $j=\max(a,c)$.

## Two squares force a fourth power

At the embedding sending the distinguished root to $\beta$, put
$P(t)=F(\beta+t)/A=t(t+d)(t+L)$. The two global square conditions give
$z,w\in\mathbb Q_p$ simultaneously with
$$z^2=-P(-1)P(1)=(1-d^2)(1-L^2),\qquad
w^2=(d-1)^2(L-1)^2-8(d-2)(L-2)z.$$
Here the choice of sign of $z$ is immaterial. We have
$2v_p(z)=h-2j$. The valuations of the two terms in the second square
are $2(h-b-j)$ and $3b+h/2-2j$. The latter is strictly smaller.
Its evenness yields **$k\equiv2b\pmod4$**.

Let $i=I/p^k$, $A_0=A/p^e$, $l=p^jL$, and $Z,W$ be the units of
$z,w$. From the product identity,
$$-I/A^4=z^2((L-d)^2-1).$$
At odd primes the two unit equations reduce to
$A_0^4 Z^2 l^2=-i$ and $W^2=8lZ$ modulo $p$.
Thus **$-64i$ must be a fourth power modulo $p$**.

At 2, $h>4j+3$ and $h\equiv2\pmod4$, so $h\ge10$.
The gap of valuations is $3h/2-5\ge4$ and $d\equiv1\pmod{16}$.
Reduce the unit equations modulo 16 to obtain
$$A_0^4 Z^2 l(l-2^{j+1})=-i,\qquad W^2=(l-2^{j+1})Z.$$
Every odd fourth power is 1 modulo 16. Hence
$(-i)(l-2^{j+1})\equiv l\pmod{16}$.
For $e=4$ the only possible $j$ is 2, forcing $-i\equiv9\pmod{16}$.

For example, for $A=p^e$ odd with $3\nmid e$ and $p>3$, a high
exponent must have $I=-27p^k$ by the modulo 8 test and the support
theorem. The fourth-power condition excludes every such high exponent
when $1728$ is not a fourth power modulo $p$, including $p=13$.
For $p=3$ the support gives $I=\pm3^k$, incompatible with
$I\equiv5\pmod8$ and $4\mid k$. These arguments are uniform in $e$.
They still require a check of the smaller exponents for each leading
coefficient. When $3\mid e$ the cluster argument can fail, so the
campaign imposes neither local conclusion at that prime.

## Exponent cover and finite gap

The [checker](valuation_cover.py) separates each repeated prime into
exponents $0,\ldots,4e+3$ and one unbounded range starting at $4e+4$.
It uses the earlier list for isolated primes and skips cases already
checked through $2e+3$. For multiple primes it keeps the full Cartesian
product, including cases with one finite and one unbounded exponent.

For $I=r\prod p_i^{k_i}$ in an unbounded range the checker combines
the modulo 8 and 5 rules with the new restrictions. Each exponent
period includes 4 when needed and the multiplicative orders of that
base in every other applicable unit test. For a test at $p_i$ remove
its entire power before reducing the remaining unit. There is no
division by a nonunit in the residue ring. A residue zero represents
arbitrarily large multiples of the period.

[The registry](valuation_classes.jsonl) stores one JSON array per
family, with $A$, signed fixed factor $r$, free primes, periods and
surviving exponent vectors, in that order. An empty final array
certifies rejection relative to the stated tests. Out of 578
one-exponent families 370 are rejected. Six of eight simultaneous
two-exponent families are rejected. Three-exponent arithmetic is
tested synthetically at $A=900$. Survivors satisfy necessary tests only.
For instance $A=121$ retains $I=-27\cdot11^k$ for $4\mid k$.

After local filtering, 2,516 additional finite pairs $(A,I)$ required
the [trace calculation](Nonmonic.md), including the singular branch.
All 1,185,277 reconstructed profiles (counted by reconstruction) failed
finite checks. There were 4,188 adjacent-zero and 1,181,089 backward
witnesses. The search allowed primes through 251 and used primes
through 71 and depths through 12, with independent forward verification
of backward failures.

## Limits of the other local tests

For each auxiliary prime from 5 through 251 and six further primes
257, 337, 673, 1009, 1153 and 1993, the checker projects depressed
cubics onto nonzero resultant residues. It tests the trace equation,
backward histories at linear roots, unit cycles and both squares on
the remaining irreducible factor for separable reductions. The last
test is necessary because at a good prime the power basis is locally
maximal (its discriminant is a unit), so integral square roots reduce
in the factor fields. At singular reductions it omits that test.
Rootless words admit the cycle $b_i=F(i+1)/F(i)$ locally.
Only 4 modulo 5 is missing. Large auxiliary primes alone gave no
additional exclusions in this projection.

The valuation pattern helper partitions $v_p(B),v_p(C),v_p(D)$
at $2e+4$, the last bin including zero coefficients. It retains all
ties at the minimum of the eleven monomial valuations in $I$.
This is exhaustive since either $C$ or $D$ is a unit, giving a
minimum below the last bin. A tie permits cancellation without forcing
it. The Eisenstein examples from the previous round were replayed
through exponent 128 at odd primes through 31. They illustrate why
the local edge alone cannot replace the global square conditions.

Run the following from the problem directory with a fresh output path.
The full witness log takes about 96 MiB.

```sh
python3 -m unittest test_valuation_cover
GP=/path/to/gp python3 valuation_cover.py /tmp/new-valuation-witnesses.jsonl
```

[Lean](RepeatedPrime.lean) checks the root-product and square identities,
valuation arithmetic given the two term valuations, unit identities,
the modulo 4 obstruction, selected residue conflicts, and soundness
of a periodic vector test. The local field argument, the underlying
number-field square theorem and the enumerated tables are paper or
computer-assisted steps. The unrestricted problem remains open.
