# A finite prime cover for quadratic heights

**Paper result with an executable finite check, 22 December 2026.**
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

## Search context and open step

The [upstream bounded-visits proof](https://github.com/lefttosolve2/open-math-agents/pull/316094)
addresses a different restriction. [Theorem 4 of Kovač and Tang](https://arxiv.org/abs/2607.28387)
compares expansions of a fixed rational with its maximal growth rate.
The prescribed base 2 has not been shown to attain that maximum.
The [rapid-series theorem](https://arxiv.org/abs/2601.21442) uses a
growth threshold for products of consecutive denominators. Our series
has single denominators at a fixed finite normalized base.

The useful feature of this calculation is that a large coefficient
family collapses to a small list of words. A next test is to allow
a fixed odd prime in the leading coefficient. Primes dividing that
coefficient cannot be used in the shift above. Even exclusion of every
quadratic would leave general trajectories open. The
[determinant theorem](Singleton.md) gives no reason for a long exact
quadratic block to occur.
