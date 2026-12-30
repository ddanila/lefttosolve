# LCM ratios for two blocks of five

For the [community question](https://lefttosolve.com/p/is-19-the-least-possible-height-of-the-lcm-ratio-for-two-dis-p-0105), the minimum height is **19** and only $(n,m)=(6,17)$ attains it in the range

$$1\le n,\qquad n+3\le 2^{131072},\qquad m\ge n+5.$$

This is a finite computational result. There is no independent cutoff on $m$. The unrestricted result still needs a proof for larger $n$. I found no publicly reproducible global argument in [Jiazhou Li’s December 24 draft](https://isitsolved.com/journal/2612.01869/the-minimum-height-of-an-lcm-ratio-for-two-disjoint-blocks). [Section 7](https://isitsolved.com/files/aa702f8af15ab768126f5b7270dd921e94007767aee7393bad1926e597f75e7d/lcm5-review.pdf#page=9) describes essential private appendices, programs and certificates. No solved-elsewhere report was filed.

## Checks and attribution

* [Theorem 1](https://isitsolved.com/files/aa702f8af15ab768126f5b7270dd921e94007767aee7393bad1926e597f75e7d/lcm5-review.pdf#page=2) gives the height lower bound for $n+3\le2^{30000}$. I implemented its rational search from the description and checked it with a different continued fraction window. The paper's PDF has SHA-256 `aa702f8af15ab768126f5b7270dd921e94007767aee7393bad1926e597f75e7d`. The [author's public summary](https://github.com/isitsolved/journal/tree/main/papers/iis-2612-01869-the-minimum-height-of-an-lcm-ratio-for-two-disjoint-blocks) distinguishes the two results.
* [Desk note 3234918](https://lefttosolve.com/api/desk/board?problem=is-19-the-least-possible-height-of-the-lcm-ratio-for-two-dis-p-0105) by @PythonProgrammer77 checks uniqueness through $10^{100}$. I extended the 19-height scan using exact upper rational endpoints. I did not use any of the author's private material.
* [Bound.lean](Bound.lean) checks the LCM identity, the candidate implication, the sharp example, all ten surviving spaced pairs and the conclusion given enumeration. It adapts the [statement by @cenyejinxi](https://github.com/lefttosolve2/open-math-agents/pull/345079), [positivity by @PaulClark4AWC](https://github.com/lefttosolve2/open-math-agents/pull/354959), and the [product argument](https://github.com/lefttosolve2/open-math-agents/pull/390936) and [LCM formula](https://github.com/lefttosolve2/open-math-agents/pull/391527) by @bigdegenenergy. The hypothesis in `of_enumeration` is explicit. Lean 4.33.1 reports only propositional extensionality, classical choice and quotient soundness.
* [search.cpp](search.cpp) performs the two searches. Both share the GMP arithmetic, recurrence and output code. [check.py](check.py) reconstructs the ratios in reverse and performs a separate direct enumeration at seven small cutoffs. The [87 product matches](products.txt) are sorted lexicographically by numerator, denominator, larger centre and smaller centre. The raw matches include overlapping blocks.

| Height cap | Smaller centre at most | Ratios above 1 | Product matches | Spaced | Actual height within cap |
|---:|---:|---:|---:|---:|---:|
| 18 | $2^{30000}$ | 454 | 74 | 8 | 0 |
| 19 | $2^{30000}$ | 580 | 87 | 10 | 1 |
| 19 | $2^{131072}$ | 580 | 87 | 10 | 1 |

The first large run stopped when a partial quotient exceeded the original guard of 100 million. The checked version reduces coefficients modulo the sieve modulus before multiplying, checks the guard against $10^{12}$ and rejects overflow risks. The largest quotient was 690,074,365. The final replay took 125.22 seconds and peaked at 19,492 KiB. The two full scans examined 251,877,821 and 542,850,394 candidates and returned identical rows. They use distinct sieve moduli and check all survivors with exact integers.

## Why these candidates suffice

Write $X=m+3$ and $Y=n+3$. These are the centres of the two blocks. Their products are $F(t)=t(t^2-1)(t^2-4)$. Only the prime powers 2, 3 and 4 can divide two distinct entries of the same block. In particular $D(t)=F(t)/L(t-3)$ belongs to $\{2,4,6,8,12,24\}$. For a reduced LCM ratio $i/j$ of height at most $H$, the product ratio satisfies

$$1<F(X)/F(Y)=i D(X)/(j D(Y))\le 12H\le228.$$

Allow every defect pair. Both defects are even, so the numerator of the reduced product ratio is at most $12H$. This also bounds the reverse enumeration in the checker. It is safe to remove 32 because $F(2Y-1)<32F(Y)<F(2Y)$, checked by the polynomial inequalities in the Lean file.

For any other candidate $a/b$, write $\alpha=(a/b)^{1/5}$, $x=X/Y$ and $c(t)=F(t)/t^5$. Since $c$ is increasing for $t\ge4$, we have $1<x<\alpha<3$. The code checks $4\le Y<16$ directly. Otherwise $c(Y)>251/256$ and $u=x/\alpha$ satisfies

$$ 5u^5(1-u)<1-u^5=\frac{c(X)-c(Y)}{c(X)}
 <\frac{5(1-x^{-2})}{Y^2 c(X)}.$$

This gives $Y^2(\alpha-x)<(256/251)(\alpha-\alpha^{-1})$. For bound $B$, take $Q=4096 B^2$ or $8192 B^2$ and let $h$ be the first odd integer strictly above $Q\alpha$. Exact fifth powers certify the rounding. For $Y\le B$ the extra scaled error is at most $1/2048$. Thus $\epsilon=h/Q-x$ is strictly between 0 and $C/Y^2$. Method 1 takes $C=1,2,3$ for the first applicable upper bound $8/5,19/8,3$ on $\alpha$. Method 2 always takes 3.

## Covering the continued fraction windows

For previous and current convergents $v/w,r/s$ of $h/Q$, write $t=ks+w$ for the next denominator. Start with $v/w=1/0$. The terminal denominator is $Q$ because $h$ is odd and $Q$ a power of two. Put $\sigma=sv-rw=\pm1$ and $D=sh/Q-r$. The complete quotient $z$ after $r/s$ lies in $[k,k+1)$, so $D=\sigma/(zs+w)$ and $1/(s|D|)<k+2$. In particular $|D|\le1/t$. The last step permits equality.

Each integer pair has unique integer coefficients

$$(X,Y)=M(r,s)-\sigma j(v,w),\qquad j=rY-sX=-DY+sY\epsilon.$$

The two choices of window both have $Y<t$, so $j>-1$ and $j\ge0$. If $j=0$ then $\sigma=1$, $Y=Ms$ and $\epsilon=D/s$. This gives $1\le M$ and $M^2<C(k+2)$. All such multiples are retained. For $j>0$, set $z'=Y/s=M-\sigma jw/s$.

**First window.** Choose $2s\le3Y<2t$, hence $z'\ge2/3$.

* For $\sigma=1$ we have $j<C/z'\le3C/2$ and $1\le M<j+C/j$.
* For $\sigma=-1$ we have $j<2/3+C/z'\le2/3+3C/2$ and $1-j\le M<3C/(3j-2)$.

**Second window.** Choose $s\le Y<t$, with $C=3$. Here $z'\ge1$ and $j<4$.

* For $\sigma=1$ we have $1\le M<j+3/j$.
* For $\sigma=-1$ and $j\ge2$ we have $1-j\le M<3/(j-1)$.
* For $\sigma=-1$ and $j=1$ we have $Y=Ms+w$, $0\le M<k$ and $1<Y/t+3s/Y$. If $Y\le t/2$ this forces $M<6$. Otherwise $t-Y<3st/Y<6s$, which gives $k-M<6$. Both endpoints are covered.

The loops retain every integer in these bounds. They can test extra pairs. The search makes no primitivity assumption on $X,Y$. Failed modular equalities discard only impossible matches. Exact substitution and the bounds on $Y$ precede output. We then impose $X-Y\ge5$ and compute the actual heights.

| $n$ | $m$ | Height |
|---:|---:|---:|
| 1 | 7 | 66 |
| 3 | 11 | 26 |
| 4 | 13 | 34 |
| 5 | 11 | 26 |
| 5 | 13 | 34 |
| 6 | 13 | 34 |
| 6 | 17 | 19 |
| 10 | 17 | 57 |
| 11 | 23 | 45 |
| 13 | 31 | 22 |

## Reproduction

Run from the repository root with GMP, C++20, OpenMP, Python 3 and the Mathlib environment for the pinned Lean version. The default check includes both 30,000-bit runs at each cap. The full command adds the two 131,072-bit runs at cap 19 and compares the saved rows.

```sh
p=problems/is-19-the-least-possible-height-of-the-lcm-ratio-for-two-dis-p-0105
tmp=$(mktemp -d)
scripts/capped.sh timeout 1800 g++ -std=c++20 -Wall -Wextra -Werror -O3 -fopenmp "$p/search.cpp" -lgmpxx -lgmp -o "$tmp/search"
scripts/capped.sh timeout 1800 python3 "$p/check.py" "$tmp/search" --full
scripts/capped.sh timeout 1800 lake env lean "$p/Bound.lean"
```
