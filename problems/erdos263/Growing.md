# A growing interval with one change of intercept

Assume positive integers $b_n$ with $b_n/a_n\to1$, where $a_n=2^{2^n}$.
Write $\ell_1(n)=\log n$ and $\ell_{j+1}(n)=\log\ell_j(n)$ with natural
logarithms. All iterated logarithms below are used only for sufficiently
large arguments.

**Corollary (paper proof).** For every fixed $0<c<1$, the reciprocal sum
is irrational if eventually

$$
\frac{b_n}{a_n}\le 1+\frac1n+\frac1{n\ell_1(n)}
          +\frac{c}{n\ell_1(n)\ell_2(n)\ell_3(n)}.
$$

This extends the [Lean logarithmic endpoint](Series.lean). The finite
argument below is checked by [TwoLines.lean](TwoLines.lean). Selection
of the growing parameters and the analytic corollary are on paper.

## A necessary lower bound under rationality

Suppose the sum is rational with denominator $q>0$. Use the full product
notation from the [endpoint argument](README.md#the-logarithmic-endpoint).

$$
D_n=q\prod_{i<n}b_i,\quad T_n=\sum_{i\ge n}1/b_i,\quad
X_n=D_nT_n,\quad Y_n=D_n/a_n,\quad W_n=Y_n/n\quad(n\ge1).
$$

Set $E_n=Y_{n+1}-Y_n-W_n$ and $f(w)=\log\log(e^e+w)$ for $w\ge0$.
Then rationality forces

$$
\limsup_{n\to\infty}\frac{E_n}{f(W_n)}\ \ge\ \frac1{2\log 2}.
$$

Indeed $Y_n\to\infty$ by the [prefix LCM argument](README.md#proof).
The endpoint argument proves that $E_n$ is unbounded above.
Suppose eventually $E_n\le\eta f(W_n)$ for a fixed
$0<\eta<1/(2\log 2)$. Consequently $W_n$ must be unbounded.

First, $W_n=O((\log n)^2)$. The exact identity
$W_{n+1}-W_n=E_n/(n+1)$ and $f(w)=O(\sqrt{1+w})$ bound each positive
increment of $\sqrt{1+W_n}$ by a constant times $1/(n+1)$, by dividing
the difference of the squares by the sum of the square roots.
Thus $Y_n=o(n^2)$. On rising steps the exact identity

$$
X_n=2Y_n-Y_{n+1}+R_n,\qquad
R_n=\frac{(Y_{n+1}-Y_n)^2}{Y_{n+1}}+D_n T_{n+1}
$$

has $0\le R_n\le1$ eventually. In fact the first term is at most
$2Y_n/n^2+2\eta^2 f(W_n)^2/Y_n=o(1)$ since
$f(W_n)^2=O(1+W_n)$ and $Y_n\to\infty$. The second is
$O(Y_n/a_n)$ by the tail estimate.

## Choosing a finite prefix

Take $\eta\log 2<\beta<1/2$. For a large integer $m$ set

$$
B=\lfloor\beta m\rfloor,\quad h=2B+2,\quad
M=L_m=\operatorname{lcm}_{i<m} b_i,\quad S=a_m^2,\quad
N=S^2,\quad C=SM.
$$

The [density argument](README.md#a-density-restriction-on-repeated-prime-factors)
gives $m-o(m)$ indices $i<m$ with $\gcd(L_i,b_i)=1$.
Only $O(\log\log m)$ have $b_i\le h$ by double exponential growth.
Choose h remaining indices. Their denominators are pairwise coprime
divisors of M, each larger than h. They need not be prime.

As $M\le\prod_{i<m}b_i=(a_m/2)\exp(o(m))$, eventually $M\le S$.
Hence $S\le C\le S^2$ and $W_N=O((\log S)^2)<C$.
For any $n\ge N$ below the higher line
$Y_n<nC+M+1+2B$, we have $W_n<C+1$. Uniformly there,

$$
E_n\le\eta f(S^2+1)=\eta m\log 2+O(1)<B-1.
$$

This uses $\log S=2^{m+1}\log 2$. Therefore $Y_{n+1}-Y_n\le C+B$
whenever we are below the higher line. Both estimates hold for arbitrarily
late n, even if the first crossing would take far longer than N.

## Why two lines suffice

By CRT choose $0\le r<M$ so that for each $0\le i<h$ the integer
$r+i$ is divisible by the corresponding selected denominator $d_i$.
Start below the first line $nC+r+2B$. At any possible crossing of a
line $nC+A+2B$ with $A=r$ or $A=M+1$, the single-step calculation in
[Crossing.lean](Crossing.lean) puts

$$
X_n\in\{A+(n-1)C+i:0\le i<h\}.
$$

The initial value is below both lines. If X never hits a first-line
interval, Y stays below the first line. Otherwise at the first hit, say
at n, Y is still below the first line at n, irrespective of the next
step. Some $d_i$ divides $X_n$ because $M\mid C$. Since $d_i\mid D_j$
for all $j\ge N$, the recurrence $X_{j+1}+D_j=b_jX_j$ preserves this
divisibility forever.

Switch to the higher line **at n itself**. Every element of its interval
is congruent to one of $1,\ldots,h$ modulo $d_i$, and $d_i>h$. This
forbids a crossing even on the switching step. Consequently
$W_n<C+(M+1+2B)/n$ for every $n\ge N$, contradicting unboundedness.
There is no assumption on when any divisor first enters X.

The formal theorem `TailCrossing.prefixBound` proves the uniform
higher-line bound from the finite prefix, initial inequality, step
bound, observation estimate and persistence. It invokes
`TailScale.run` to construct the first interval. The
[tests](test_two_lines.py) include composite moduli, arbitrarily delayed
hits represented by large indices, and failure controls for misaligned
slopes and short moduli.

## Deriving the corollary

For the proposed upper rate, the recurrence gives

$$
W_{n+1}\le W_n\left(1+\frac{1}{(n+1)\ell_1(n)}
  +\frac{c}{(n+1)\ell_1(n)\ell_2(n)\ell_3(n)}\right).
$$

Taking logs and using $\log(1+x)\le x$, compare the two decreasing
summands with the integrals of $1/(x\ell_1 x)$ and
$1/(x\ell_1 x\ell_2 x\ell_3 x)$ respectively. Their antiderivatives
are $\ell_2 x$ and $\ell_4 x$. This gives
$W_n=O(\ell_1(n)\ell_3(n)^c)$ and
$E_n\le 2W_n/\ell_1(n)$ eventually.

For clarity, a bound in terms of n alone is insufficient here.
If $W_n\ge\sqrt{\ell_1(n)}$, then $f(W_n)\ge\ell_3(n)-\log 2$,
so $E_n/f(W_n)\le O(\ell_3(n)^{c-1})$. Otherwise the same quotient
is at most $2/\sqrt{\ell_1(n)}$. Its upper limit is at most zero,
contradicting the necessary lower bound.

## Remaining gap

For the stronger target with last term $c/(n\ell_1(n)\ell_2(n))$,
the analogous upper estimate only bounds the positive excess by
$O(\ell_2(n)^c)$. At a line of slope C one gets at best
$O((\log C)^c)$ by this comparison, whereas the prefix above supplies
width of order $\log\log C$. A modulus assembled from much smaller
divisors could change the estimate. The density argument controls their
number but supplies no such size guarantee. Varying the intercept solved
the stabilization issue only. The double exponential size bound and
the absence of a rate for the unrestricted question remain separate
obstacles.

### A conditional route to the stronger target

Here is a precise size condition that would suffice for the stronger
target, for a given $0<c<1$. Suppose that for arbitrarily large even h
there are h pairwise coprime divisors $d_i>h$ of $L_k$ for some k,
with product M, such that along those choices

$$
\log(k+M)=o(h^{1/c}).
$$

For example, polynomial bounds in h on k and on each $d_i$ would
suffice, since $h\log h=o(h^{1/c})$. This condition is additional.

The stronger rate gives $W_n=O(\log n\,(\log\log n)^c)$ by the
same summation argument. The observation error tends to zero on rising
steps since $\Delta Y_n\le 2Y_n/n$ eventually. If W is bounded then
the necessary lower bound above contradicts $E_n\le2W_n/\log n$.
Otherwise take $B=(h-2)/2$, $S=k+M$, $N=S^2$ and $C=SM$.
Again $W_N<C$. Below the higher line $W_n<C+1$. When
$\log n\le S^3$, we get $E_n\le O((\log S)^c)=o(h)$, while for
$\log n>S^3$ we have $E_n\le 2(C+1)/S^3$. Thus the step bound holds
in both ranges. CRT on these divisors and the same two-line proof now
contradict unbounded W. The abstract Lean lemma `twoLines` allows
this choice of M, independently of the size of the full LCM.

For the unrestricted question the exact recurrence gives
$E_n=W_n(n(b_n/a_n-1)-1)$. Convergence alone permits this to be much
larger than the interval width. For example, rounding
$a_n(1+1/\sqrt n)$ down for $n\ge1$ gives $\log Y_n=2\sqrt n+O(\log n)$
and $E_n\sim Y_n/\sqrt n$. This example tests the growth estimate
only. It makes no claim of rationality. A further argument would have
to exploit the arithmetic of the integer observations or supply a
different obstruction.
