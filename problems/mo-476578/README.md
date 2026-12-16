# MO 476578 — why bounded prime supports cannot telescope

[Sun's question](https://mathoverflow.net/questions/476578) asks whether
$h(n)=\sigma(n)/\varphi(n)$ takes every rational value at least one.
On the [problem desk](https://lefttosolve.com/p/mo-476578), @zhoubobby
reports in note #849155 that each $(k+1)/k$ through k = 4096 has a
squarefree witness with at most three primes. Multiplying those witnesses
would telescope if they were pairwise coprime. The obstruction below
applies even when prime powers are allowed.

## A necessary number of distinct primes

Suppose $h(n_k)=(k+1)/k$ for $b\le k<2b$, with the $n_k$ pairwise
coprime. Let M count distinct primes in their product. Then for every
fixed $1<c<\sqrt{2}$, **M exceeds $b^c$ for all sufficiently large b**.

For each prime power with positive exponent,

$$
\frac{p+1}{p-1}\le h(p^a)
=\frac{1-p^{-a-1}}{(1-1/p)^2}<\left(\frac p{p-1}\right)^2.
$$

All factors exceed one, so a prime dividing $n_k$ must satisfy
$p\ge2k+1$. The product of h over all the witnesses is exactly two.
Choose $c<d<\sqrt2$. If $M\le b^c$, the primes exceeding $b^d$
contribute at most $2b^c/(b^d-1)$ to the natural logarithm of this
product, by $\log(1+t)\le t$. The remaining primes contribute a
multiplicative factor at most

$$
\left(\prod_{2b<p\le b^d}(1-1/p)^{-1}\right)^2
\longrightarrow d^2
$$

by [Mertens' product theorem](https://mathworld.wolfram.com/MertensTheorem.html).
Thus the upper bound tends to a number strictly below two, a contradiction.
The same proof with endpoint $\lfloor Rb\rfloor$ works for any fixed
$R>1$ and $1<c<\sqrt R$. It rules out any fixed polynomial bound on
the support sizes of a *single* pairwise coprime family for all k, by
choosing R large enough.

## Finite obstruction inside the reported range

The bound for M distinct primes is largest when using the first M primes
above 2b, because $p/(p-1)$ decreases. The [check](capacity.py) sieves
these primes and rounds each multiplication by the squared upper bound
upwards to a multiple of $10^{-30}$. The first count where the rounded
bound reaches two is a necessary lower bound on M.

| b | k range | Necessary M | Three per witness would give at most |
|---:|---:|---:|---:|
| 512 | 512–1023 | 1,966 | 1,536 |
| 1,024 | 1,024–2047 | 4,761 | 3,072 |
| 2,048 | 2,048–4095 | 11,711 | 6,144 |

Run `scripts/capped.sh python3 problems/mo-476578/capacity.py`.
The last block requires at least one witness with six or more distinct
prime divisors. This leaves direct representations of individual
rationals open. Indeed the telescoped value two itself has witness 3.
