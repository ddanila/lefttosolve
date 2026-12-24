# Two tests for arbitrary cubic tails and exclusion of the monic case

**Computer-assisted paper proof for review.** Under the hypotheses of
[CubicTail](CubicTail.md), suppose the heights are eventually cubic.
After dividing late heights by their stabilized adjacent gcd, their
polynomial cannot be monic. This result has **no coefficient bound**.
The unrestricted Erdős problem and the general nonmonic case remain open.

## Normalization and resultant

Write the divided heights as $Y_i=F(i)$ with
$F(t)=At^3+Bt^2+Ct+D$, $A>0$. Adjacent heights are coprime. The edge

$$b_i^2 Y_i+Y_{i+2}=(b_i+b_{i+1})Y_{i+1}$$

still holds and for each fixed modulus the inputs are eventually units
(apply [CubicPrime](CubicPrime.lean) to each prime divisor). The parity
and mod-three arguments of [CubicTail](CubicTail.md) apply to the
divided heights. The second difference is even and the constant third
difference is divisible by six, giving integer coefficients by Newton
interpolation. Thus $A=1$ exactly when the divided third difference is
six. Translation of the index does not affect the hypotheses.

Define the integer $I=\operatorname{Res}(F(t),F(t+1))/A^2$. Direct
elimination gives

$$I=A^4+6CA^3+(9C^2+27D^2-2B^2)A^2+
(4C^3-6CB^2-18BCD)A+B^4+4DB^3-C^2B^2.$$

For $F(t-B/(3A))/A=t^3+ut+v$ this is
$A^4 R$, where $R=(u+1)^2(4u+1)+27v^2$. Irreducibility gives $I\ne0$
since a shared root with the translate would make the two cubics equal.

**Every prime divisor of $I$ divides $6\gcd(A,B)$.** For $p>3$ with
$A\ne0$ in the prime field, depress and scale as above. If $R=0$ and
$u+1\ne0$, put $s=-3v/(2(u+1))$. Then $12s^2+4u+1=0$ and
$s-1/2,s+1/2$ are both roots. If $u=-1$, then $v=0$ and use 0 and 1.
For $A=0$, $B\ne0$ the invariant reduces to
$B^2(B^2+4BD-C^2)$ and the first root is $-(B+C)/(2B)$.
These roots give adjacent zeros in every $p+1$ consecutive heights,
impossible by coprimality. When both leading coefficients vanish,
$I$ vanishes automatically and this test supplies no root.

## Small primes and an unbounded monic sieve

For modulus $m$ start with all units as possible inputs at index zero.
For each phase $i=0,\ldots,m-1$, keep every unit $c$ satisfying the edge
with some current unit $b$. Reject adjacent heights sharing any divisor
of $m$ greater than one. Repeat whole periods to stabilization. This
descending finite iteration is necessary since the tail contains
arbitrarily long complete periods beginning at phase zero. It uses no
division by possibly singular heights.

The [local checker](cubic_monic.py) finds the following exact restrictions.

* For $A$ odd, divide by the leading coefficient modulo 8, which preserves
  $I$ since $A^4=1$ there. Running the test over all three remaining
  coefficients leaves $I\bmod 8\in\{3,5,7\}$. For even $A$ and odd $B$,
  exhaustive testing modulo 8 leaves only 4.
* For $5\nmid A$ the same normalization modulo 5 leaves $I\bmod 5$
  in $\{1,2,3\}$.
* If $3\mid I$ and $3\nmid\gcd(A,B)$, checking adjacent zeros modulo
  3 forces $3\nmid AD$, $B=3h$, $C=3k-A$. Here $v_3(I)=3$ exactly.
  Substitution gives
  $$I/27=A^2((D+h)^2-k^2)+A(-6khD-4kh^2+4k^3)
       +4h^3D+3h^4-3k^2h^2.$$
  The right side is nonzero modulo 3 for all $A,D$ units and all
  $h,k$ (81 residue tuples before the unit restrictions, checked in tests).

Consequently if $\gcd(A,B)=1$ then $I$ is in
$\{\pm1,\pm27\}$ for odd $A$ and $\{\pm4,\pm108\}$ for even $A$.
For a **monic** polynomial, modulo 8 excludes 1 and modulo 5 excludes
$-1$. Only $r=I=\pm27$ remain.

Put $x=-12(u+1),\ y=108v$. We obtain a rational point $P$ on

$$E_r:\quad y^2=x^3+9x^2+432r.$$

For monic inputs $u,v$ have only powers of 3 in their denominators.
At the primes below, $P$ reduces to an affine point and the original
height polynomial is a translate of $t^3+ut+v$ in the prime field.
Translation preserves the existence of arbitrarily long paths.

[PARI calculations](cubic_monic.gp) give coincident lower and upper
[rank bounds](https://pari.math.u-bordeaux.fr/archives/pari-dev-2102/msg00003.html)
of 1 and trivial torsion on each curve. Use $G=(0,108)$ for $r=27$
and $G=(36,216)$ for $r=-27$. The table lists every possible multiplier
of $G$ surviving the local unit test. The Python checker enumerates
the finite groups independently of GP.

| $r$ | good prime | group order | order of $G$ | surviving multipliers modulo its order |
|---:|---:|---:|---:|---|
| 27 | 13 | 10 | 5 | 1, 2, 4 |
| 27 | 17 | 20 | 20 | 5, 13, 15 |
| -27 | 7 | 6 | 6 | 1, 5 |
| -27 | 17 | 24 | 8 | 2, 6 |

To justify using the same multiplier, write $G=eH$, $P=fH$ for a
generator $H$ of the rational group. For the positive sign, the order
20 reduction implies $\gcd(e,20)=1$. For the negative sign the order
6 reduction implies $\gcd(e,6)=1$. In each case $e$ is invertible
modulo both finite group orders, so $n=f/e$ modulo their LCM works at
both primes. Neither sign permits such an $n$. For the positive sign
the sets disagree modulo 5 and for the negative sign they disagree
modulo 2. This proves the claimed monic exclusion on paper. The rank
calculation and finite enumeration are outside Lean.

## Independent backward obstruction over a cubic field

This route applies also to nonmonic irreducible cubics. Use the depressed
polynomial $f=x^3+ux+v$, a root $\alpha$, $K=\mathbb Q(\alpha)$,
$a_j=f(\alpha+j)$, and $z_j=b_j a_j-a_{j+1}$ in a local word.
At a root the terminal condition is $z_0=-a_1$. Earlier states satisfy
$z_j(z_j+a_{j+1})=a_jz_{j+1}$. No $a_j$ for $j\ne0$ vanishes in $K$
by irreducibility. For every fixed finite length, exclude the finitely
many primes of bad reduction, zero divisors in the word or denominators.
At each remaining degree-one prime choose an arbitrarily late index
congruent to $\alpha-B/(3A)$ in the residue field. The integer edge
gives a local solution there.

As in [the quadratic argument](GenusTwo.md), any prescribed automorphism
of a multiquadratic extension over $K$ occurs at degree-one primes by
[Chebotarev](https://encyclopediaofmath.org/wiki/Chebotarev_density_theorem).
Higher residue degrees have Dirichlet density zero, bounded by the
convergent sum of $3/p^2$. This works for cyclic and nonnormal cubic
fields alike. This gives three necessary tests.

1. $S=-a_{-1}a_1$ must be a square $T^2$ in $K$. Otherwise inert primes
   exclude the first step.
2. At least one $h_T=a_{-1}^2+4a_{-2}T$ for the two choices of $T$
   is a square in $K$. If neither is, one automorphism flips both roots.
3. For each sign with nonsquare $h_T$, list $h_T$ itself. For every
   square branch and each $W^2=h_T$, list
   $a_{-2}^2+2a_{-3}(W-a_{-1})$. If the list contains no zero and no
   odd subproduct that is a square, one automorphism flips all listed
   roots. Indeed assigning 1 in $\mathbb F_2$ to each square class is
   consistent exactly when every relation has even length. Such an
   automorphism eliminates every branch. Failure of this test makes
   no claim of global solubility.

### Rational elimination

In the basis $1,\alpha,\alpha^2$ we have
$S=(u+1)^2-9v\alpha-3(u+1)\alpha^2$ and $N(S)=R^2$.
Choose $N(T)=R$ by sign and write $t=\operatorname{Tr}(T)$,
$e=(t^2-\operatorname{Tr}(S))/2$. The characteristic equation gives
$(S+e)T=tS+R$. The denominator is nonzero because irreducibility
implies $v\ne0$ and $S$ is nonconstant. The first square requires

$$(t+u+1)^2((t-u-1)^2-4(4u+1)(u+1))
=108(2t+6u+3)v^2.$$

This follows by expanding $(t^2-\operatorname{Tr}S)^2=
8Rt+2((\operatorname{Tr}S)^2-\operatorname{Tr}(S^2))$.
For each sign $\sigma$, put
$V=a_{-1}^2(S+e)^2+4\sigma a_{-2}(tS+R)(S+e)$.
The second test requires a rational $w$ and $r'$ with
$(r')^2=N(V)$ and
$$(w^2-\operatorname{Tr}V)^2=8r'w+
2((\operatorname{Tr}V)^2-\operatorname{Tr}(V^2)).$$
Here $w$ is the trace of a square root of $V$. These are necessary
equations. The program checks actual square roots, avoiding any converse
assumption. For example $u=-1/4$ makes $S=(3\alpha^2-3/4)^2$ for
every $v$, so first-step exclusion alone cannot work universally.

## Reproduction and limits

Run `GP=/path/to/gp ./check-cubic.sh` (GP 2.17, C++17, Python 3).
[Enumeration](cubic_box.cpp) scans $1\le A\le N$ and $|B|,|C|,|D|\le N$,
retaining coefficient gcd one. After the support test take the smallest
$B$ in the box among all integer translates. The [field code](cubic_field.gp)
uses the monic defining polynomial $g(y)=A^2F(y/A)$ and shifts by $A$,
scaling all word entries by a common rational factor. It rejects reducible
polynomials and tests square roots exactly. Counts are successive.

| $N$ | primitive | support | translates represented | irreducible | first square | second square | after third obstruction |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 20 | 1,270,687 | 7,052 | 4,177 | 3,074 | 534 | 2 | 0 |
| 50 | 47,551,343 | 34,386 | 19,168 | 16,240 | 2,242 | 4 | 0 |

All four second-step survivors give $(u,v)=(-19/16,1/32)$.
Independently, [finite replay](cubic_sieve.py) finds witnesses for
every irreducible representative using odd primes through 41. At bound
50, 9,046 have an adjacent-zero witness. The other counts by chosen
depth 1 through 6 are 4,518, 795, 1,073, 331, 165, 312. The checker
tries primes first and verifies each backward rejection by forward
enumeration of initial inputs. The example $32x^3-38x+1$ fails modulo
5 on the word $(1,2,1,0,1)$ at depth three.

[Lean](CubicObstruction.lean) proves primitive stabilization and its
connection to the slowdown classification, the two backward square
identities, the shift and depressed identities, the finite resultant
obstruction, the general word checker implication with the depth-three
example, the elliptic identity and the final incompatible residue pairs.
It does not certify the full searches, Chebotarev or the Mordell–Weil
calculation.

For remaining nonmonic cubics the curve parameter is $I/A^4$ and primes
of $\gcd(A,B)$ can enter $I$. Neither the two fixed curves nor the finite
box controls that family. The supercubic and unrestricted slowdown
questions also remain.
