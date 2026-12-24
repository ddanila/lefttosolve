# A finite trace test for nonmonic cubic tails

**Computer-assisted paper result for review.** Under the
[primitive cubic reduction](CubicObstruction.md), write the eventual
divided height as $F(i)=Ai^3+Bi^2+Ci+D$, with integer coefficients
and $A>0$. Use $I$ for the translated resultant divided by $A^2$.
The unrestricted Erdős problem remains open.

The main new reduction gives a **finite list for each fixed pair
$(A,I)$**, including the singular case. It does not need a rank bound.
Let $\mathcal A$ contain 1 through 100, every prime power at most 500,
and $2^k$ for $1\le k\le16$. The exact calculation excludes the following
cases without bounds on $B,C,D$.

* Every $A\in\mathcal A$ with $\gcd(A,B)=1$.
* Every squarefree $A\in\mathcal A$, with arbitrary $B$.
* Every remaining $A\in\mathcal A$ for which
  $v_p(I)\le 2v_p(A)+3$ at every $p^2\mid A$.

There is also an infinite exclusion independent of the range.
Suppose $A$ is odd, $3\mid A$, $5\nmid A$ and every prime dividing
$\gcd(A,B)$ is 1 modulo 40 (including the coprime case).
By the prior small-prime tests $2,3\nmid I$. All remaining prime
divisors are 1 modulo 40 by the resultant obstruction. Thus
$I\equiv\pm1\pmod {40}$. The positive class fails modulo 8 and
the negative class fails modulo 5.

## From the elliptic equation to signed divisors

Put $s=A^2$, $U=3AC-B^2=3su$ and
$$X=-4U-12s,\qquad Y=8B^3-36ABC+108A^2D=108A^3v.$$
Here $x^3+ux+v$ is the depressed monic form. Then
$$Y^2=X^3+9sX^2+432sI.$$
Dividing $X,Y$ by $A^2,A^3$ changes the parameter to $I/A^4$.
This generally changes the curve. For instance the family has sections
$(0,\pm108A)$ for $I=27$ and $(0,\pm216A)$ for $I=108$.
A uniform reduction to the two monic curves cannot be assumed.

By the [first backward square argument](CubicObstruction.md), the trace
$t$ with the specified norm sign satisfies
$$(t^2-9u^2-12u-3)^2=4(I/A^4)(2t+6u+3).$$
This is a factorization of the earlier trace equation. Set $T=st$,
$N=2T+2U+3s$ and $W=T^2-U^2-4sU-3s^2$. Then
$$W^2=4IsN.$$
This equation is monic in $T$ over the integers, so its rational
solution $T$ is integral. Put $d=N+s$. Direct expansion gives
$$4W=d(N-7s-4U)+4s^2.$$
Squaring and reducing modulo $d$ now gives the key restriction
$$d\mid16s^2(s^2+4I).$$

When $s^2+4I\ne0$, enumerate both signs of every divisor. Recover
$N=d-s$, require $IN$ a nonnegative square, and try both signs of
$W=2A\sqrt{IN}$. Then
$$U=(N^2-6sN-3s^2-4W)/(4d).$$
Require integral $U,T$ and a square right side of the elliptic equation.
Try both signs of $Y$. Translation changes $B$ by a multiple of $3A$,
so loop through $0\le B<3A$ with $B^2\equiv-U\pmod{3A}$. Recover
$C=(U+B^2)/(3A)$ and $D=(Y-8B^3+36ABC)/(108A^2)$ exactly.
Reject nonintegral or imprimitive coefficients. Check the original
invariant again. The trace condition is only necessary, which is why
every surviving profile is separately checked by finite congruences.

## Singular curve

If $A^4+4I=0$, then
$(2u+1)^2(4u+5)+108v^2=0$. Irreducibility excludes $v=0$.
With $q=6v/(2u+1)$,
$$u=-(3q^2+5)/4,\qquad v=-q(q^2+1)/4.$$
For a root $\alpha$ of the depressed cubic $f$, a first square root is
$Z=\alpha^2+q\alpha+(q^2-1)/4$. The two choices are exactly $\pm Z$.
The second square requires at least one of the following polynomials,
the norms of $f(\alpha-1)^2\pm4f(\alpha-2)Z$ multiplied by 16, to be
a nonnegative rational square.

$$-20412q^6+24300q^4+24624q^3-15228q^2+8208q-8811,$$
$$-26244q^6-47628q^4+23760q^3+49788q^2+7920q+21837.$$

Both are negative for $|q|\ge4$. Hence $m=3Aq$ satisfies
$|m|<12A$ and is integral because $m^2=-4U-15A^2$.
Use $Y=-m(m^2+9A^2)$ and the same reconstruction. The
[symbolic GP checks](nonmonic_identities.gp) verify the square,
both norms and the bounds. Enumerating all smaller $m$ deliberately
keeps candidates that could still fail the second square.

## Which resultants must be tested?

Start with the [support theorem](CubicObstruction.md).
For $p\nmid A$ the only possibilities besides exponent zero are
$v_3(I)=3$ at 3. If $p\mid A$ but $p\nmid B$, the only possible
positive exponent is $v_2(I)=2$ at 2, which is then required.
These statements use the moduli 8 and 3 checks and adjacent coprimality.

For $p\mid B$ with $v_p(A)=1$ the following exhausts the possibilities.

* If $p>3$ and $C$ is a unit, only $4AC^3$ has valuation one.
  If $p\mid C$ then $D$ is a unit, and only $27A^2D^2$ has valuation two.
* At 3 a unit $C$ gives valuation one. Otherwise $D$ is a unit.
  If $v_3(B)=1$ then $4DB^3$ gives valuation three. If $9\mid B$,
  the minimum comes from $4AC^3$ when $v_3(C)=1$ and from
  $27A^2D^2$ when $9\mid C$, giving four and five respectively.
* At 2 divide the polynomial modulo 8 by the odd unit $A/2$.
  This preserves $I$ modulo 8. Enumerating $B$ even and $C,D$ not
  both even with the unit-edge test leaves $I=4\pmod8$.

This gives a finite procedure for **any given squarefree leading
coefficient**. For repeated primes the campaign uses the stated
valuation cutoff as an explicit additional hypothesis. The other
small-prime tests are applied only where their hypotheses hold.

### Why lifting a single local test has limits

For odd $p$, $k\ge2$, put $h=p^k$ and consider
$$F(x)=x(px+1)(p(x+1)+1)+h(x^2+2).$$
It is primitive and Eisenstein at 2. Symbolic expansion gives
$I=hJ$ with $J\equiv-4p\pmod{p^2}$, so $v_p(I)=k+1$.
The constant input $b_i=1+2p$ solves every edge modulo $p^2$,
and $F(x)\equiv x\pmod p$ prevents adjacent zeros there.
This family shows the limitation of that local test alone.
It need not satisfy the global prime support or other orbit tests.

## Exact computations

Run `GP=/path/to/gp ./check-nonmonic.sh` in this directory with
PARI/GP 2.17 and Python 3. It prints a fresh directory for witness,
rank and reduction records. All modular rejections below have
independent forward checks or adjacent zeros. Rows overlap.

| Condition | Leading coefficients | Pairs $(A,I)$ | Profiles | Adjacent | Backward | Largest witness prime |
|---|---:|---:|---:|---:|---:|---:|
| Coprime | 187 | 387 | 287 | 0 | 287 | 31 |
| Squarefree | 131 | 1,250 | 393 | 50 | 343 | 37 |
| Repeated primes with cutoff | 56 | 3,685 | 1,452 | 86 | 1,366 | 37 |

For a separate box search run
`GP=/path/to/gp CUBIC_EXTRA_BOUND=100 ./check-cubic.sh`.
Among 749,507,743 primitive tuples, 99,472 pass resultant support,
giving 52,198 translation representatives and 46,930 irreducibles.
All fail finite checks at primes through 59, using depth at most six.
Of the 6,346 exact first-square survivors, 1,704 are singular and
fail the second square. The divisor procedure independently recovers
every other first-square survivor. The four second-square survivors
again fail at depth three.

### Independent group calculation

The optional [rank survey](nonmonic_rank.gp) takes the 387 coprime
cases. It uses minimal models, rank upper bounds, independent points,
torsion generators and saturation below 83. For each completed curve,
[the sieve](nonmonic_sieve.py) reduces at good primes from 5 through
61 away from $A$. Each checked finite group has order less than 83,
so the saturated subgroup surjects onto the rational group's reduction
simultaneously at these primes. Indeed its index is invertible modulo
the LCM of the orders. In the scaled model enumerate affine points
with admissible cubic unit cycles. Infinity is impossible for the
integral coordinates at these primes.

For each trial modulus $M$ use the same free coefficient vector modulo
$M$ at all primes. Allow the full subgroup generated by the $M$-fold
multiples and all torsion at each prime independently. Empty intersection
excludes the curve. The limit of 3,000 vectors affects only the search
for this independent certificate. On the recorded run, the 40 rank-zero
curves were all excluded. The sieve excluded 110 of 121 rank-one,
47 of 108 rank-two and 6 of 49 rank-three curves. It left all 12
higher-rank curves, and 56 incomplete rank or point calculations and
one singular curve were kept separate. The divisor proof needs none
of these rank results.

[Lean](Nonmonic.lean) checks the integral elliptic identity, coefficient
congruences, trace factorization and clearing, divisor and reconstruction
identities, finite bound, leading valuation expansions, singular identity
and negativity, modular square identities, the final residue conflict and
the implication from incompatible vector sets. The general number-field
argument, prime case analysis and enumerations are paper or computer
arguments. No unrestricted Lean result or upstream submission follows.
