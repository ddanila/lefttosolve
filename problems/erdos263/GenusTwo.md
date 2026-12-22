# Two curves for all quadratic tails in Erdős 263(i)

**Paper argument, 22 December 2026.** A hypothetical rational counterexample
with eventually quadratic scaled heights can have only finitely many
normalized discriminants, independently of the prime support of the
leading coefficient. This argument does not give the complete list.
The [bounded check](genus_two.py) below eliminates all candidates it finds.
Neither part is formalized in Lean.

## From the orbit to two squares

Write the eventual height as $Y_n=P(n)=An^2+Bn+C$, clearing a fixed
denominator in all heights if necessary. Here $A>0$. Put
$D=(B^2-4AC)/A^2$. The [seed equation](Singleton.md) gives
$z_i=b_iY_i-Y_{i+1}$ and $z_{i+1}=b_i z_i$.

First exclude rational-square $D$, including zero. The gcds of adjacent
heights divide their successors, so each divides the second difference
$2A$. They stabilize. Divide the tail by their common value. Adjacent
heights are now coprime, hence so are $z_i$ and $Y_i$. If a prime
divides $b_i$, it divides every later $z_j$, so it can divide neither
$Y_j$ nor $b_j$ for $j>i$ (use $Y_{j+1}=b_jY_j-z_j$). Thus the inputs,
eventually greater than one, supply arbitrarily large distinct primes.
A rational root of the height polynomial would give arbitrarily late
zeros modulo every sufficiently large prime, a contradiction.

Take $s^2=D$ and $K=\mathbb Q(s)$. Center the index at the root
$\alpha=(-B/A+s)/2$ and divide heights and denominator states by $A$.
The resulting formal word is $a_j=P(\alpha+j)/A=j(j+s)$.
For every degree-one prime of $K$ outside finitely many exceptions,
reduce $\alpha$ into the prime field and choose an arbitrarily late
integer index in that residue class. Thus every fixed finite backward
word ending there must admit denominator residues satisfying

$$z_0=-a_1,\qquad z_{j+1}=z_j(z_j+a_{j+1})/a_j\quad(j<0).$$

Here $z$ denotes the normalized state. All the negative-index divisors
in any fixed word are nonzero in $K$ since $s$ is irrational.

The first step forces $z_{-1}^2=D-1$. Consequently there is $T\in K$
with $T^2=D-1$. Otherwise the quadratic extension adjoining its square
root has inert primes of positive density by
[Chebotarev](https://encyclopediaofmath.org/wiki/Chebotarev_density_theorem).
Degree greater than one contributes zero Dirichlet density since
$\sum_p p^{-2}$ converges. At the second step at least one of

$$ (1-s)^2\pm 4(4-2s)T $$

must be a square in $K$. If neither is, their two quadratic extensions
are identical or have biquadratic compositum. In both cases an
automorphism changes both square-root signs. Chebotarev gives a
degree-one prime where both branches fail. Absorb the choice of sign
into $T$.

This uses a special two-branch argument. For more branches, local
solubility everywhere need not give a global root. The methodological
precedent is [Krumm's local-global analysis of quadratic dynamics](https://arxiv.org/abs/1508.03830),
especially the Frobenius criterion in Section 2. His iteration theorem
concerns a fixed map, whereas our maps vary.

## Elimination

Write the second square as $(v+ws)^2$ with $v,w\in\mathbb Q$.
Since $T^2$ is rational, $T=t$ or $T=ts$ for rational $t$.

* If $T=t$, then $D=1+t^2$, $vw=-1-4t$ and
  $v^2+Dw^2=1+D+16t$. Here $w=0$ would force $t=-1/4$ and a
  negative $v^2$. Set $r=w$.
* If $T=ts$, then $D=1/(1-t^2)$, $vw=-1+8t$ and
  $v^2+Dw^2=1+D-8tD$. Here $v=0$ forces $t=1/8$ and
  $w^2=63/64$, impossible over the rationals. Set $r=v$.

With $X=r^2$ the two respective equations are

$$ (16+X^2-X)t^2+2(4-8X)t+(1-X)^2=0,$$
$$ (64+X-X^2)t^2+2(4X-8)t+(1-X)^2=0.$$

For an equation $at^2+2bt+c=0$, take $y=(at+b)/r$.
Expanding $(b^2-ac)/X$ gives the respective curves

$$ C_-:\quad y^2=-31+45r^2+3r^4-r^6,$$
$$ C_+:\quad y^2=63-45r^2-3r^4+r^6.$$

Both map to $y^2=u^3-48u+16$ via $u=1-r^2$ and $u=r^2-1$ respectively.
The cubic has no multiple roots (evaluate at its critical points
$\pm4$), and neither $1$ nor $-1$ is a root. Thus both sextics are
squarefree and the smooth projective curves have genus two.
[Faltings' theorem](https://arxiv.org/abs/2401.09396) gives finitely
many rational points. Each gives at most two values of $t$, hence
finitely many $D$. This says nothing about the number of translations
or scales for a fixed $D$.

## Bounded check and the bad-prime issue

Run `python3 genus_two.py` under the repository cap. For positive
reduced $r=a/b$ with both $a,b\le1000$ it finds the following.
Signs of $r,y$ add no candidates. Discard $t=0$ and zero denominators.

| Curve | $r$ | $D$ | Witness prime |
|---|---:|---:|---:|
| minus | 1 | $5/4$ | 11 |
| plus | 1 | $64/63$ | 19 |
| plus | 3 | $-1/63$ | 11 |
| plus | $3/5$ | $676/675$ | 11 |
| plus | $3/5$ | $37249/36225$ | 19 |

The code tests the word $4x^2-D$ at a root modulo the indicated
prime and independently propagates every possible starting state.
Its listed words have no earlier zero. The selected prime need not
be a unit for the original leading coefficient. To justify exclusion
at **all** scales, choose the prime of $K$ with $s$ reducing to twice
that root. The displayed word, after shifting and dividing by 4, is
exactly the reduction of $j(j+s)$. The composed backward condition
on the earliest state is a polynomial over $K$ with integral
coefficients and unit leading coefficient at this prime, obtained
by composing the forward transitions and subtracting the required
final state. A rootless reduction gives a Frobenius lift fixing no
root in its splitting field. Indeed all roots are integral there,
and a fixed root would reduce into the prime field. Chebotarev
therefore supplies infinitely many degree-one witnesses away from
any finite set of bad primes, as in the [earlier word argument](Words.md).

## What would close this branch

Determine the rational points on the two curves, or sieve their images
against further modular words. Compute both elliptic quotient ranks
before choosing an algorithm. [Bianchi and Padurariu](https://arxiv.org/abs/2212.11635)
treat bielliptic genus-two curves of Jacobian rank two. Applicability
to these particular curves remains unchecked. If no further candidates
survive, the [constant determinant theorem](EventCosts.md) would force
infinitely many determinant changes. Irregular trajectories would remain.
