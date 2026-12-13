# A015827 — classifying shifted prime pairs

[OEIS A015827](https://oeis.org/A015827) asks for infinitely many positive
$k$ with $\varphi(k+9)\mid\sigma(k)$. Robert Israel's comments there and
on [A015849](https://oeis.org/A015849) give the families $k=6p$ and $k=p$.

## An explicit converse

Write $k=cp$ and $k+9=dq$ with positive cofactors and primes $p,q$,
where $p\nmid c$ and $q\nmid d$. The [checked theorem](../../proofs/oeis-a015827.R1.H1.lean)
classifies **all** solutions satisfying $q-1>\sigma(c)|c+d-9|$.

By multiplicativity we need $\varphi(d)(q-1)\mid\sigma(c)(p+1)$.
Multiplying by $c$ and using $c(p+1)=d(q-1)+c+d-9$ shows that
$q-1$ divides $\sigma(c)|c+d-9|$. The strict bound forces $c+d=9$.
Then cancel $q-1$ to get the equivalent test $c\varphi(d)\mid d\sigma(c)$.
Of the eight positive splits, exactly three pass.

| $c$ | $d$ | Prime relation | $\sigma(k)/\varphi(k+9)$ | Example $k$ |
| --- | --- | --- | --- | --- |
| 1 | 8 | $p+9=8q$ | 2 | 31 |
| 3 | 6 | $p+3=2q$ | 4 | 33 |
| 6 | 3 | $2p+3=q$ | 3 | 78 |

For each other fixed pair of cofactors, every solution has
$q\le 1+\sigma(c)|c+d-9|$, hence there are only finitely many.
A preliminary check over $1\le c,d\le20$ and $11\le p<3000$ found
3,767 eligible tuples in the strict range, including 27, 95 and 145
solutions in the respective rows.

The [reduction](../../reductions/oeis-a015827.R1.lean) asks for unbounded
prime pairs on the union of the three lines. This remains open. Even if
these families were finite, solutions outside the strict range could
still establish the original conjecture.

## Filing

Official lint and kernel checks accepted R1 on statement `9009133f13`
and H1 on the staged reduction `1b4271a0e4`. [Receipt #92956](https://lefttosolve.com/api/submissions/56a9f00efed98f984b1e367a)
covers R1. Check the merged parent and competition before filing H1.
