# Excluding quadratic scaled heights by two elliptic quotients

**23 December 2026. Computer-assisted paper proof for review.** Under
the hypotheses of [the reduction](GenusTwo.md), an eventual quadratic
with positive leading coefficient is impossible. The argument only
needs points whose discriminants pass the backward words. It makes no
claim to determine either curve's entire rational point set.

## From admissibility to four small neighbourhoods

Use the notation of the reduction. Put $\epsilon=-1,+1$ respectively,
$u=\epsilon(r^2-1)$ and $d=-31,63$ respectively. The two images are

$$P=(u,y)\in E,\qquad R=(d/r^2,dy/r^3)\in F,$$

where $F=B,C$ respectively and the right sides of the Weierstrass
equations $y^2=f(x)$ are

| Curve | $f(x)$ | Rank bounds | Torsion order | Tamagawa numbers at 2,3,7,31 |
|---|---|---|---:|---|
| E | $x^3-48x+16$ | 1,1 | 1 | 1,3,1,1 |
| B | $x^3+45x^2-93x-961$ | 1,1 | 1 | 1,1,1,2 |
| C | $x^3-45x^2-189x+3969$ | 1,1 | 3 | 1,3,3,1 |

These are [PARI/GP calculations](quotient_heights.gp) using ellrank,
elltors and elllocalred. For $G=(-4,-12)$ on $E$, ellsaturation up to
1200 leaves $G$ unchanged. Thus the index $I$ of its span is coprime to
all primes below 1200. This limited saturation suffices. Write $IP=mG$,
so there is a single $n=m/I$ modulo $18\,018\,000$. At each sieve prime
$q$ the group order is below 1200 and the order $k$ of $G$ divides
$18\,018\,000$. Consequently $P$ reduces to $nG$ there.

Here is the [finite sieve](quotient_sieve.py). Use odd primes up to
1000 away from 3, 7 and 31 satisfying the order test. At infinity
require the leading coefficient $\epsilon$ to be square, by dividing
the sextic by $r^6$. Otherwise test $X=1+\epsilon u$ for squareness.
Keep $X=0$. For both roots $r$ try $t=(ry-b)/a$ with the coefficients
of $at^2+2bt+c$ in the reduction. Keep degeneracies including $a=0$,
poles of $D$, and $D=0$ in the residue field. For the other cases
compute $D=1+t^2$ or $1/(1-t^2)$ respectively. Reject that choice if
some $s^2=D$ has an impossible backward word of length at most eight
with no earlier zero. A nonzero square ensures a degree-one prime in
$\mathbb Q(\sqrt D)$, so the Frobenius argument in the reduction
applies even when $q$ divides the original scale.

Starting at modulus one, lift surviving classes to the lcm with $k$,
discard failures and skip steps that remove nothing. At the final
modulus $18\,018\,000$ there are six and nine survivors respectively.
Projecting to $L=720720$ gives precisely

$$ C_-:\ \pm3,\qquad C_+:\ 0,\pm2,\pm3.$$

[The replay](quotient_cert.py) records the primes and rebuilds the
intersection using only 34 failed words across 14 primes. It uses
$4x^2-D$ at $x=s/2$ and scales the states by four. Independent forward
enumeration checks the backward tests in [the tests](test_quotient.py).

After simultaneous negation of $r,y$ if necessary, take $n_0=3,2,0$
as applicable. Then $I(P-P_0)$ is a multiple of $LG$, where
$P_0=n_0G$. The reference points are as follows.

| Sign | $n_0$ | $r_0$ | $P_0$ | $R_0$ |
|---|---:|---:|---|---|
| minus | 3 | 1 | $(0,4)$ | $(-31,-124)$ |
| plus | 3 | 1 | $(0,4)$ | $(63,252)$ |
| plus | 2 | 3 | $(8,12)$ | $(7,28)$ |
| plus | 0 | $\infty$ | $O$ | $(0,63)$ up to sign |

For $\ell=2,3,7,31$, respectively, the multiples $10,9,8,26$ of $G$
have $x$-valuations $-2,-4,-2,-2$. Each multiplier divides $L$.
Thus $P-P_0$ has formal depth at least $1,2,1,1$ on the displayed
model, measured by $v_\ell(-x/y)$. Multiplication by $I$ is invertible
on the finite quotient by each indicated neighbourhood. Indeed the
orders there have only small factors by the component numbers, the
nonsingular reduction group and the successive formal group quotients.
At 2 the displayed formal group corresponds to depth two on the
minimal model by the change below.

Take the working prime $p=13$ for minus and $11$ for plus. The order
of $G$ modulo $p$ is 16 in both cases and $16p$ divides $L$. Hence
$P-P_0$ has depth at least two at $p$. At finite centres translation
by a formal point with parameter $z$ gives
$u-u_0=2y_0 z+O(z^2)$ with integral coefficients by Weierstrass addition.
Thus locally we can choose the sign so $r\equiv r_0\bmod p^2$.
At infinity $v_p(1/r)\ge2$. The height function below is invariant
under either sign change individually, so these local choices do not
assume extra global congruences.

## Equality of the heights at the centre

Use [Bianchi and Padurariu, Theorem 2.3 and its proof](https://arxiv.org/pdf/2212.11635)
with cyclotomic log $\log p=0$. Write $\lambda$ for the local heights
in the twice-denominator-log convention, $h$ for their sum, and
$\mathrm{Log}$ for the elliptic logarithm using $dx/(2y)$ on the
displayed models. On each rank-one curve $h=\alpha\,\mathrm{Log}^2$
on rational points by quadraticity, with $\alpha$ evaluated on any
non-torsion point. Set $J=\lambda_p-\alpha\,\mathrm{Log}^2$ on each
curve. The product formula gives

$$\rho=J_E(P)-J_F(R)-2\log r
=\sum_{\ell\ne p}(-\lambda_{\ell,E}(P)+\lambda_{\ell,F}(R)+2\log |r|_\ell).$$

Use minimal models for local heights throughout, translating both
$p$-local functions back to the displayed models by the same scaling
constant, which cancels. In fact at 2 the minimal coordinates are
$((x-a)/4,(y-4)/8)$ with $a=0,-15,15$ for $E,B,C$. Elsewhere the
models are minimal. See [Bianchi, §2A](https://arxiv.org/pdf/1904.04622)
for the local rules. At nonsingular reduction the height is
$\log\max(1,|x_{\min}|_\ell)$. For integral singular reduction the
component correction is constant on a component and invariant under
negation. Since the component groups here have order at most three,
the nonidentity classes at a fixed place give the same correction.

* Outside 2, 3, 7, 31 the summand vanishes by good reduction and
  the two coordinate formulas, including when $r$ has a zero or pole.
* At finite centres $u-u_0$ is divisible by 4 at 2, and $r$ is odd.
  Both minimal abscissae are integral. At the other three primes $r$
  is a unit with $r^2\equiv r_0^2$ except at 3 for $r_0=3$.
  There $v_3(u-8)\ge3$ by the translation formula, so $v_3(r)=1$
  and $63/r^2$ is a unit, nonsingular on $C$ modulo 3.
  Thus both images have the same singular or nonsingular status as
  at the centre, since at odd primes the abscissa determines this.
* At the infinite centre $|r|_\ell>1$ at the four places.
  The first height cancels $2\log|r|_\ell$ at odd places, and the
  second point has the status of $(0,63)$ up to sign. At 2 the first
  height has an additional $2\log 2$ and the second has exactly
  $2\log 2$, since $63/r^2\equiv0\bmod4$. Thus the local sum equals
  that for $(0,63)$ on $C$ with the 2-adic correction subtracted.

It follows that $\rho=\rho_0$ at any surviving rational point.
At infinity this means the extended value. In displayed coordinates
$\lambda_{p,E}(P)-2\log r$ tends to zero, so the value is
$-J_C(0,63)$ with the displayed normalization. Equivalently on minimal
coordinates the first limit is $-2\log 2$, exactly the correction
in the preceding sum by the rank-one identity for $(0,63)$.

## Uniqueness inside each neighbourhood

Here are details of the precision argument. Use the ordinary integral
sigma function in [Mazur, Stein and Tate, §1](https://wstein.org/papers/pheight/pheight.pdf).
In the displayed coordinates $\sigma(z)=z+O(z^3)$ is odd and integral,
and $\lambda_p=-2\log\sigma$ in the formal group. For
$m=\#F(\mathbb F_p)$ or the corresponding order on $E$, write
$x([m]Q)=A_m(x)/\psi_m^2$ using division polynomials. On the finite
discs in the table below $y$ and $m$ are units. The multiplication
formula gives, up to a constant independent of $Q$,

$$m^2\lambda_p(Q)=\log A_m(x)-\log(x([m]Q)\,\sigma([m]Q)^2).$$

The numerator is a unit on the disc by good reduction and the
absence of base points of the multiplication map. The last product
extends at the identity as $1+O(z^2)$ with integral coefficients.
The formal parameter of $[m]Q$ is integral analytic in the local
coordinate $x-x_0$ and takes values in $p\mathbb Z_p$. Thus when
$v_p(x-x_0)=k\ge2$ the second log changes by a multiple of $p^{k+1}$,
also at a torsion centre. Integrating the regular differential gives
$\Delta\mathrm{Log}=\Delta x/(2y_0)\bmod p^{k+1}$, since terms of
degree $j\ge2$ have valuation at least $jk-v_p(j)$.

Write $l=\mathrm{Log}(Q_0)/p$, $H=h(Q_0)/p$ modulo $p$.
For non-torsion rows $l$ is a unit, so $v_p(\alpha)\ge-1$.
This also holds for the torsion row by another row on the same curve.
The square of the logarithm increment times $\alpha$ therefore
vanishes modulo $p^{k+1}$. We obtain
$\Delta J\equiv s\,\Delta x\bmod p^{k+1}$ with

$$s=\frac{A_m'(x_0)}{m^2 A_m(x_0)}-\frac{H}{l y_0}\pmod p,$$

omitting the last term for torsion.

| $p$ | Curve | $Q_0$ | $m$ | $l$ | $H$ | First term | $s$ |
|---:|---|---|---:|---:|---:|---:|---:|
|13|E|$(0,4)$|16|11|7|3|12|
|13|B|$(-31,-124)$|10|3|0|4|4|
|11|E|$(0,4)$|16|9|7|10|4|
|11|C|$(63,252)$|18|0|0|7|7|
|11|E|$(8,12)$|16|6|8|6|1|
|11|C|$(7,28)$|18|1|10|10|1|
|11|C|$(0,63)$|18|10|10|2|6|

To reproduce these entries set $N=\mathrm{lcm}(m,6)$, so
$U=[N]Q_0$ is formal at $p$ and in the identity components everywhere.
For non-torsion rows, modulo $p^2$,

$$\mathrm{Log}(Q_0)\equiv -x(U)/(Ny(U)),\qquad
h(Q_0)\equiv \log(\mathrm{num}(x_{\min}(U)))/N^2.$$

Indeed the minimal model still has $a_1=0$, so
$x_{\min}\sigma_{\min}^2=1+O(z_{\min}^2)$. The local contributions
away from $p$ add the log of the reduced denominator, giving the
numerator formula. For a unit $a$, $\log(a)/p\equiv-(a^{p-1}-1)/p$
modulo $p$. The GP script repeats the computation with $2m$.

For finite $r_0$ the coefficient of $\Delta r$ in $\Delta\rho$ is

$$2\epsilon r_0s_E+2d\,s_F/r_0^3-2/r_0.$$

It is respectively 12 modulo 13, 8 modulo 11 and 10 modulo 11 in
the order of the finite centres. Thus a nonzero difference of
valuation $k\ge2$ cannot give equal heights. At plus infinity let
$w=1/r$ have valuation $k\ge2$. Then $x(P)=w^{-2}-1$,
$\lambda_{p,E}(P)-2\log r=O(w^2)$ by the sigma expansion, and
$\mathrm{Log}(P)$ has valuation $k$. The table gives
$v_p(\alpha_E)=-1$. The second image moves by $O(w^2)$ at $(0,63)$
up to sign, so its $J$ changes by a multiple of $p^{2k}$. Nothing
can cancel the first squared-log term of valuation $2k-1$.

Consequently only $r=\pm1$ on minus and $r=\pm1,\pm3$ on plus
remain. Substitution, excluding $t=0$ and poles, gives
$5/4,64/63,-1/63$. All three fail the [explicit words](GenusTwo.md).
This completes the proposed exclusion without a height bound.

## Scope and replay

[GenusReduction.lean](GenusReduction.lean) checks the two elimination
identities, reciprocal map, five example failures and the conditional
determinant implication. [QuotientWords.lean](QuotientWords.lean)
checks the 14 masks using [CoverEval](CoverEval.lean). The field
argument, elliptic arithmetic, sieve coverage and height proof remain
outside Lean. Independent review of those steps is needed before
treating this as a verified theorem. See [the test commands](Mass.md).

Combined with [EventLimit](EventCosts.md), this forces infinitely many
changes of the three-by-three determinant on any rational counterexample.
There is no frequency bound or accumulated loss estimate here. The
unrestricted irrationality question remains open.

## Arithmetic audit, 23 December

A [second implementation](quotient_audit.py) uses standard Python
integer and rational arithmetic. It takes the Lean masks as data.
It enumerates the images from $r$ in each finite field, multiplies
$G$ by binary doubling and strikes classes from a vector of length
18,018,000. The projected classes and all six and nine unprojected
survivors agree with the first implementation. Both implementations
retain singular projections, poles and zero discriminant residues.
The degree-one step needs a nonzero square at the witness prime.
The Frobenius lift in [the reduction](GenusTwo.md) only uses the fact
that a fixed integral root reduces to a fixed residue. It does not
require distinct reduced roots. One then applies Chebotarev away
from the finitely many exceptional primes.

There is a shorter saturation check conditional on rank one and trivial
torsion on $E$. Each row below has $q\mid N=\#E(\mathbb F_p)$ and
$[N/q]G\ne O$ over that field. If $G=qP$ in $E(\mathbb Q)$ this
would contradict $[N]P=O$ after good reduction.

| Index prime $q$ | 2 | 3 | 5 | 7 | 11 | 13 | 29 | 31 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Witness $p$ | 11 | 17 | 17 | 5 | 43 | 31 | 61 | 83 |

These cover the factors of the sieve modulus and all the reduction
orders used by the sieve. At 2 the minimal good reduction group has
order 5. At 3 and 7 the nonsingular groups have orders 3 and either
6 or 8, respectively. At 31 the good group has order 26. The listed
component numbers, working primes and deeper formal quotients add no
other factors. This proves exactly the index exclusions used above.
[The GP script](quotient_heights.gp) repeats the rank computation on
the minimal models with supplied points of infinite order, and checks
the changes of coordinates. Both rank calculations use PARI.

For the height table the second implementation uses $5N$ in place
of $N$ and the division polynomial recurrence in place of ellxn.
It lifts $x$ to $x+p$ modulo $p^2$, correcting $y$ by the tangent
slope, to evaluate $A_m'$ by a first difference. All seven rows and
three slopes agree. In reviewing the local comparison, the exceptional
places to keep are the nonminimal scaling at 2 in both charts, the
unit $63/r^2$ at 3 near $r=3$, and the extension at plus infinity.
The common change of scale cancels in the finite difference of local
heights. At infinity it contributes the separate constant shown above.
The torsion centre uses the logarithm bound from another point on $C$.
The calculations check the arithmetic used with
[Bianchi and Padurariu, Theorem 2.3](https://arxiv.org/pdf/2212.11635)
and [Bianchi, Propositions 2.2 and 2.4](https://arxiv.org/pdf/1904.04622).
They do not certify those applications in Lean or replace external review.
