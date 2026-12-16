# A306238 via reflected factorials

For [A306238](https://oeis.org/A306238), let k be the first positive
divisor candidate for which the integer quotient of n! by k is odd.
The [landed near case](https://github.com/lefttosolve2/open-math-agents/blob/4651e135645a3d1c35b01eb0e33b299d218f52c6/proofs/oeis-a306238.R1.H1.lean)
proves k prime when $1<n$ and $k\le 2n$.

## Certificate checked by Lean

Take a prime $p=n+j+1\le 2n$ with $n\ge2$. Wilson's theorem gives
$n!j!\equiv(-1)^{j+1}\pmod p$ by reflecting the last j factors of
$(p-1)!$. Thus if an odd $r<p$ satisfies $rj!\equiv(-1)^{j+1}\pmod p$,
it is the remainder of n! modulo p. Since n! is even and p is odd,
the quotient is odd. Minimality gives $k\le p\le 2n$.
[Wilson.lean](Wilson.lean) checks this implication in QuotientSieve.near.

## Counting the certified inputs on paper

Let $N(X)$ count the indices $2\le n\le X$ with $k\le2n$.
The following bound counts distinct n, allowing several witness primes.

$$N(X)\gg \frac{X\log\log X}{\log X\log\log\log X}.$$

For $j\ge2$ write $F=j!$ and $s=(-1)^{j+1}$. Given a prime $p>j+1$,
choose the unique $1\le t<F$ with $tp\equiv-s\pmod F$. Then
$r=(tp+s)/F$ lies strictly between 0 and p. The parity of r depends
only on p modulo $2F$. Exactly half the reduced classes work.
Indeed the two lifts of each unit modulo F both remain units and
give the same t, which is odd. Their r values differ by t.
[check.py](check.py) tests the pairing for j from 2 through 8 and
compares with direct division at all eligible primes below 1000.

Let $J=\lfloor\log\log X/\log\log\log X\rfloor$ and take $2\le j\le J$.
For primes $X/2<p\le X$, the index $n=p-j-1$ meets the certificate's
size conditions for large X. Since $2J!\le(\log X)^2$, the
[Siegel–Walfisz theorem](https://en.wikipedia.org/wiki/Siegel%E2%80%93Walfisz_theorem)
gives $(1+o(1))X/(4\log X)$ such indices per j, uniformly after summing
the errors over the eligible classes.

For two different shifts with difference h, an overlap requires primes
p and p+h in that interval. Let $z=\sqrt{\log X}$ and let Q be the
product of the primes up to z. We have $Q\le z^z\le\sqrt X$ for large X.
Of the reduced classes modulo Q, only a fraction

$$\prod_{\ell\mid Q,\ \ell\nmid h}(1-1/(\ell-1))
\le \frac{h}{\varphi(h)}\prod_{\ell\mid Q}(1-1/\ell)
\ll \frac{h}{\varphi(h)\log z}$$

can give both primes, since p must avoid $-h$ modulo every such prime.
The reciprocal of the last product dominates the harmonic sum through z.
The [Brun–Titchmarsh bound](https://en.wikipedia.org/wiki/Brun%E2%80%93Titchmarsh_theorem)
per admissible class therefore bounds the overlap by
$O(Xh/(\varphi(h)\log X\log\log X))$.
Also $\sum_{h\le J}h/\varphi(h)\ll J$, by expanding each ratio as
$\sum_{d\mid h}\mu^2(d)/\varphi(d)$ and bounding the resulting
constant by $\prod_\ell(1+1/(\ell(\ell-1)))$ over primes.
Total pair overlap is $O(J^2 X/(\log X\log\log X))=o(JX/\log X)$.
Subtracting it gives the claimed lower bound.

This estimate does not control every n. A fixed list of shifts can
even miss arbitrarily long intervals by imposing compositeness of
each proposed prime with separate CRT conditions. The open case still
needs to handle least candidates above 2n, including n = 12 and 19
where the near bound itself fails.
