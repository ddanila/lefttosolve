# A finite prime cover for quadratic heights

**Lean result, 22 December 2026.** [DyadicCover](DyadicCover.lean) verifies
the original bound using [all 48 cases](CoverWord.lean).
Suppose positive integer heights $Y_i$ satisfy the exact seed equation

$$b_i^2Y_i+Y_{i+2}=(b_i+b_{i+1})Y_{i+1}.$$

They cannot agree on arbitrarily long intervals with a fixed quadratic
$P(i)=Ai^2+Bi+C$ with integer coefficients and $A$ a positive power of
two (including 1). The shift of the interval is arbitrary. The same
holds for integer-valued quadratics with leading coefficient $1/2$ by
doubling all heights. No input band or convergence is needed.

This also excludes such eventual **reduced** numerator profiles in a
rational counterexample to Erdős 263(i). Indeed a polynomial with
positive leading coefficient has adjacent ratio tending to one.
Since $g_i u_{i+1}/u_i\to1$, the positive integers $g_i$ eventually
equal one. Then the reduced heights satisfy the same equation.
[The earlier Lean theorem](MonicHeight.lean) covers the monic case.

## Reduction to 48 words

Write $E=B^2-4AC-A^2$. If an odd prime $p$ divides $E$, choose $i$
with $2Ai+B=-A$ modulo $p$. The identity

$$4AP(i)=(2Ai+B)^2-A^2-E$$

shows that $P(i),P(i+1)$ vanish but $4AP(i+2)=8A^2$ modulo $p$.
This contradicts the seed equation within any block of $p+2$ heights.
This includes $E=0$, when we can choose 3.

Otherwise $E=\pm2^m$. At every odd prime put $x=i+B/(2A)$, so

$$4P(i)/A=4x^2-1-E/A^2.$$

Multiplication by a nonzero constant preserves the equation. For
$p=3,5,7,13,241$ we have $2^{24}=1$ modulo $p$. Thus, simultaneously
for those five primes, multiplication by $2^k$ gives the normalized word

$$Q(x)=2^k(4x^2-1)+s,\qquad s=-\operatorname{sign}(E),\quad
 k\equiv 2\log_2 A-m\pmod {24}.$$

Take $0\le k<24$. Each shift runs through all residues in $p$ steps.

## Checking a word

Set $z_i=b_iY_i-Y_{i+1}$. The seed equation implies
$z_{i+1}=b_i z_i$. This remains true after reduction and common scaling.
At a root $r$ the required value is $z_r=-Q(r+1)$. For the preceding
$j$ nonzero heights the only forward transition is

$$z_{t+1}=z_t(z_t+Q(t+1))/Q(t).$$

Run `python3 quadratic_cover.py`. Each row gives $s,k,p,r,j$.
The [checker](quadratic_cover.py) finds missing preimages backward,
then independently tries all $p$ starting residues forward, including
zero. It checks primality, the exponent period and the nonzero divisors.
Thirty-six cases need one step, six need two, four need three, and
one each need four and five. The longest witness has $s=-1,k=2$,
$p=241,r=86,j=5$.

An interval of $p+j+1$ heights contains the required word, since the
starting position has $p$ choices and the word uses $j+2$ heights.
Hence **247 heights suffice whenever $E$ has no odd prime divisor**.
In the other case the bound $p+2$ can depend on the coefficients.
The argument also works for any $A$ coprime to all five test primes
when $-E/A^2$ reduces to the same signed power of two at all five.

## Extending the cover to a second prime

[SmoothBlock](SmoothBlock.lean) proves finite exclusion when
$A=2^a q^b$ for $q$ equal to 3, 5 or 7 and arbitrary nonnegative
exponents. [SmoothTrajectory](SmoothTrajectory.lean) applies this
directly to **twice** the reduced numerator recovered from the inputs.
This includes integer-valued profiles with half-integer leading coefficient.
For an escaping exact trajectory with ratio approaching one and eventually
nonzero adjacent minors, infinitely many second differences of the covered
form force infinitely many changes in the three by three determinant.
This uses [the constant determinant theorem](EventCosts.md).
No uniform length bound across all coefficients is claimed.

If any prime outside $\{2,q\}$ divides $E$, the adjacent zeros argument
above works with that prime. Otherwise $-E$ is a signed product
$\pm 2^n q^m$. At primes where both bases have period dividing 30,240
the coefficient $-E/A^2$ equals $\pm 2^i q^j$ with
$i=n+30238a$ and $j=m+30238b$. The checker treats both signs.
The required word is now $4x^2-1+\left(\pm2^i q^j\right)$.

The [search](smooth_cover.py) tries odd primes up to 1,000 and histories
up to depth 12. Each refinement lifts surviving exponent pairs to the
next modulus and tests primes whose two periods divide that modulus.
The counts include the sign.

| Exponent modulus | $q=3$ | $q=5$ | $q=7$ |
|---:|---:|---:|---:|
| 24 | 252 | 168 | 264 |
| 120 | 230 | 140 | 422 |
| 720 | 92 | 172 | 296 |
| 5,040 | 2 | 8 | 20 |
| 10,080 | 2 | 2 | 8 |
| 30,240 | 0 | 0 | 0 |

The [generator](make_cover.py) emits [35 masks](CoverData.lean)
covering 660 distinct prime and coefficient pairs, and the
[successive lists](CoverStages.lean). Run it in this directory under
the repository cap to reproduce both files. A bit at $c$ marks a
rejected coefficient. The matching 14-bit field stores the starting
residue in its low 10 bits and the depth in the remaining four.
[CoverEval](CoverEval.lean) tests all 125,112 starting residues across
the selected pairs using a projective recurrence. With $z=u/v$ it
updates $(u,v)$ to $(u(u+a_{i+1}v),a_i v^2)$. The polynomial invariant
$u=zv$ also holds when a divisor vanishes. [CoverLift](CoverLift.lean)
checks the exponent partition. The kernel checks the packed data and
the empty final lists using ordinary reduction. Python is outside the
trusted proof.

## Search context and open step

The [upstream bounded-visits proof](https://github.com/lefttosolve2/open-math-agents/pull/316094)
addresses a different restriction. [Theorem 4 of Kovač and Tang](https://arxiv.org/abs/2607.28387)
compares expansions of a fixed rational with its maximal growth rate.
The prescribed base 2 has not been shown to attain that maximum.
The [rapid-series theorem](https://arxiv.org/abs/2601.21442) uses a
growth threshold for products of consecutive denominators. Our series
has single denominators at a fixed finite normalized base.

All three two-prime searches closed before a number-field obstruction
was needed. For general $A$, primes dividing $A$ cannot be used in the
shift. A fixed finite list of test primes can all divide $A$. Extending
the cover uniformly would require a source of further primes or a
different argument at those divisors. The unrestricted problem remains open.
