# A343017 growth bound

Let $S_n$ be the sum of the first $n$ terms and $g_n$ the
second largest positive gap below $a(n-1)$ among their subset
sums. For $n\ge6$ there are exactly $n-1$ gaps between
$a(n-1)$ and $a(n)$. All gaps below $a(n)$ are permanent,
since later terms are larger. Thus $g_n$ is the $(n+1)$-st
largest gap below $a(n)$. The reflected gaps lie above $a(n)$
by the published $a(n)<S_n/2$ bound. Reflection maps the
$n+1$ largest such gaps to $n+1$ gaps at most $S_n-g_n$, so
$a(n+1)\le S_n-g_n$.
[Maas's subset-sum gap proof](https://oeis.org/A343017/a343017_3.txt)

A sufficient condition for improving the published exponential base
is $g_n\ge(2/3)a(n-1)$ eventually. Under this condition,

```text
a(n+1) <= a(n) + a(n-1)/3 + a(n-2) + ... + a(1).
```

For $r=37/20$, the sum of the coefficients weighted by their
powers of $r^{-1}$ is bounded by $r/(r-1)-(2/3)/r<r$.
Induction from any finite prefix then gives $a(n)=O(r^n)$.
The second-largest-gap condition remains unproved.

Exact subset-sum bitmaps for the published terms checked the
reflection bound and the proposed condition for $6\le n\le40$, covering every published term needed through $a(41)$.
The smallest observed $g_n/a(n-1)$ was $10/13$, at $n=6$.
The reflection bound was attained at $n=7,9,12,14,15,16,17,18,21,29,30,34,39,40$.
[OEIS data](https://oeis.org/A343017/b343017.txt)

Equality in the reflection bound holds precisely when every integer
in the middle interval $[a(n),S_n-a(n)]$ is a subset sum. The
endpoints are represented by the term $a(n)$ and its complement.
All gaps above the interval are reflections of gaps below $a(n)$,
so their $(n+1)$-st entry is $S_n-g_n$. A gap in the middle would
come before all of them and make the bound strict.

The interval checker extends the exact calculation through
`n = 300` without a bitmap indexed by the maximum sum. When a
term is appended, it unions the disjoint intervals of existing
subset sums with a translated copy and merges adjacent runs.
It reproduces all 41 published terms and checks the equality
criterion as well as the bound. The minimum gap ratio remains
10/13 at n = 6 throughout the computed prefix.

```sh
python3 problems/a343017/check_intervals.py 300 --b-file b343017.txt
```

## Middle gaps and the next term

Write $H_n$ for the permanent positive gaps below $a(n)$ and
$D_n=S_{n-1}-a(n)$. The middle interval after appending $a(n)$
is $[a(n),S_{n-1}]$. A point $a(n)+t$ in that interval is a
subset sum exactly when $t$ or $D_n-t$ is a subset sum of the
first $n-1$ terms. The first alternative takes the new term.
The second follows by reflecting the old subset sums about their
total $S_{n-1}$.

Consequently, if $0\le D_n<a(n-1)$, the number $C_n$ of
middle gaps is the number of ordered pairs $u,v\in H_{n-1}$
with $u+v=D_n$. When $C_n\le n$, the next term lies above
$S_{n-1}$, and $D_{n+1}$ is exactly the $(n+1-C_n)$-th largest
member of $H_n$. In particular $0\le D_{n+1}<a(n)$,
so the pair-count formula continues to apply. This reduces
propagation of the short middle interval to bounding a single
additive representation count at each step.

Exact computations through $n=200$ confirmed the short middle
interval and checked the pair counts independently against the
union of represented intervals. The largest observed $C_n/n$
for $7\le n\le200$ was $1/2$, at $n=8$. A uniform bound on
these representation counts and the growth bound remain open.
