# Exact search for separated binomial ratios

For [Erdős 686](https://www.erdosproblems.com/686) the two targets are
$\binom bk=R\binom ak$ with $R=4,25$, $a\ge k$ and $b\ge a+k$.
The [ratio-25 desk](https://lefttosolve.com/p/Erdos686.erdos_686.variants.twenty_five.R1.H2)
suggested approximating the ratio of the two midpoints. We can enumerate
a complete strip of lattice points without assuming the fraction is reduced
or is a continued-fraction convergent.

The Python search found no solution for either ratio for $3\le k\le40$
and $A=2a-k+1<2^{128}$. This is a bounded computation. Larger lengths
and midpoints remain open. No Lean certificate is claimed.

## Why the strip suffices

Put $B=2b-k+1$ and $r=R^{1/k}$. Pair symmetric factors in the doubled
falling factorials. Each pair contributes $(B^2-d^2)/(A^2-d^2)$
for a positive offset $d\le k-1$. This exceeds $(B/A)^2$.
A possible middle factor contributes $B/A$. Hence $B<rA$.
At least one pair has ratio at least $r^2$, since otherwise the full
product would be less than $R$. Consequently

$$
0<rA-B\le\frac{(r^2-1)(k-1)^2}{rA+B}<12k/A.
$$

Indeed $r-1/r\le2(r-1)$ and $k(r-1)\le6$ by convexity of
$25^x$ on $[0,1/3]$, using $25^{1/3}<3$.

Set $D=2^{256}$ and find $U=\lceil Dr\rceil$ by integer comparisons.
For each dyadic interval $N\le A<2N$ the bound implies

$$
0\le N^2(UA-DB)\le (12k+2)ND,
$$

since $N^2\le D$. With $W=(12k+2)D$ the coordinates
$(WA,N^2(UA-DB))$ have basis $(W,N^2U),(0,-N^2D)$.
Swaps and integer column subtractions preserve the lattice.
For the resulting basis $u,v$ and point $P=iu+jv$, the determinant
formula for $j$ gives $|j|\le NW(|u_1|+2|u_2|)/|\det(u,v)|$,
and similarly for $i$ with $v$. Intersect the interval for $i$
with both coordinate inequalities. Finally recover the original indices
and test the binomial equality exactly.

## Reproduction

Run from the repository root.

```sh
scripts/capped.sh python3 problems/erdos686/check_lattice.py
scripts/capped.sh python3 problems/erdos686/lattice.py
```

The check compares complete small rectangles and witness sets with direct
enumeration for ratios 4, 12 and 25. The positive control is
$\binom{10}3=12\binom53$. The main run prints 76 empty lists.
