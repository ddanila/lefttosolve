# Practical numbers plus pentagonal numbers

Let $P(k)=k(3k-1)/2$ for $k\ge 0$. For any even $a\ge4$, set $m=3\cdot2^a$. The following intervals admit practical-plus-pentagonal representations:

| $a\bmod 6$ | $n\bmod 3$ | Interval |
| --- | --- | --- |
| 0 | 2 | $2m^2\le n\le 5m^2/2$ |
| 2 | 0 | $2m^2\le n\le 5m^2/2$ |
| 4 | 1 | $2m^2\le n\le 5m^2/2$ |

Take $z=2^{a+1}$ and $S=(z+1)/3$. Since $a$ is even,
$3S=z+1$, and $S$ is odd. The residues of $S$ modulo three
are respectively $1,0,2$, from the powers of two modulo nine.
The table imposes $S\equiv 2n\pmod 3$.

The upstream reduction at blob `008bf8655d572379fd5026b2f9f411baeab8c7e4`
proves that $u\mapsto P(2u)=u(6u-1)$ permutes the residues modulo
$m$. Indeed the difference at $u,v$ factors as
$(u-v)(6(u+v)-1)$, and the second factor is coprime to $m$.
Choose an even root $k=2u$ in $0\le k<2m$. Then
$k\equiv n\pmod 3$. Let $k'$ be the representative of $S-k$ modulo
$2m$ in the same interval. We have $k'\equiv k\pmod 3$ and
$3(k+k')-1\equiv0\pmod z$. Thus $2m=3z$ divides
$$
  2(P(k)-P(k'))=(k-k')(3(k+k')-1),
$$
and $P(k')\equiv n\pmod m$. Since $S<2m$, the sum $k+k'$ is
either $S$ or $S+2m$. The smaller root $j$ is at most
$$
  (S+2m)/2=10m/9+1/6.
$$
If $j=0$ then $P(j)=0$. For $j\ge1$ the quadratic is increasing
on the range in question, so $P(j)\le 50m^2/27-1/24<2m^2$.

Now $n-P(j)=mq$ for a positive integer $q$ and
$q\le n/m\le 5m/2$.
The base $m=3\cdot2^a$ is practical, with
$\sigma(m)=4(2^{a+1}-1)\ge 5m/2$ for $a\ge4$.
The practical-product lemma already in the upstream reduction gives
that $mq$ is practical whenever $1\le q\le \sigma(m)+1$. This
proves the interval assertion with no restriction modulo five.

An exact enumeration checked the smallest roots and the bounds at
$a=4,6,8,10$. The interval proof applies to all exponents in the
table. For a fixed residue modulo three, successive allowed exponents
differ by six and the interval scales by $4096$, leaving gaps. The
full leaf still requires representations throughout those gaps. The
interval argument has not been formalized in Lean.
