# A362889 — a lower bound for visits to multiples

For each fixed positive integer $m$, let $V_m(N)$ count terms divisible by
$m$ in the first $N$ terms of [A362889](https://oeis.org/A362889).
Then

$$V_m(N) = \Omega_m(N^{2/5}).$$

This is an informal argument. It strengthens the recurrence idea in
@wzwzwz9394's [desk note #2395259](https://lefttosolve.com/p/oeis-a362889).
The remaining gap is that a multiple of $m$ may have many other prime
factors. In particular this does not force any pure power of a given prime.

## Three steps at a time

Fix $N\ge3$ and $m\ge 3$. The cases 1 and 2 follow by using 3 and 4.
Write $a_n=b_nt_n$ for $3\le n\le N$, with $b_n$ the prescribed
squarefree base and $t_n$ the least positive multiplier giving an unused
term. Set $t_1=t_2=1$. Write $S_n$ for the set of primes dividing $a_n$,
$T=\max t_n$, $P=\pi(T)+3$, and $K=m-1$.

For $n\ge4$ put $h=\max(S_{n-3}\cup S_{n-2})$ and
$q=\max(S_{n-2}\cup S_{n-1})$. When the base at $n$ is a nonempty
product of missing primes, any prime $p$ in that product satisfies

$$p\in S_{n-3}\quad\text{or}\quad p\le t_{n-1}.$$

Indeed if $p\le h$ and it was absent at both $n-3,n-2$, it would have
been supplied at $n-1$. If $p>h$, then $q>p$ must come from $t_{n-1}$,
since the base at $n-1$ uses only primes up to $h$ or the very next prime.
The alternative base at $n$, used when the product is empty, is a single
prime.

Consequently each $S_n$ contains at most one prime above $T$. This
holds directly for the first three terms $1,2,3$ and follows by induction
from the preceding inclusion, as no multiplier contributes such a prime.
A prime above $T$ can first appear only as the next prime after a pair
covering every smaller prime. That pair contains at most two primes above
$T$. Thus **at most $P$ distinct primes** occur in the prefix.

Fix one residue class modulo three and count its indices $3\le n\le N$.
Call an index exceptional if $t_n>K$ or $t_{n-1}>K$. Write $e$ for
their number in this class and $L_n=\{p\in S_n:p>K\}$. At an ordinary
index with $|L_n|\ge2$ we have $L_n\subseteq L_{n-3}$ by the inclusion
above. Each uninterrupted run of ordinary indices therefore has at most
$P$ distinct sets of size at least two, forming a descending chain.
Once the size drops below two it stays below two until an exception.
Over all runs there are also at most $1+P$ empty or singleton sets.
In the first run the initial index is 3, 4 or 5 and has at most one
large prime, so only the runs after exceptions can contribute larger sets.

Each fixed $L_n$ at ordinary indices allows at most
$D=K2^{\pi(K)}$ values of $a_n$. The large primes of the base are
exactly $L_n$, its small primes form a subset of the primes up to $K$,
and $t_n\le K$. All terms are distinct. Hence the class has size at most

$$e + D(1 + P + Pe).$$

In particular, $e$ cannot stay bounded in any class, since $T\le N$
by the least unused rule and $\pi(N)=o(N)$. This proves that the
multipliers are unbounded in at least two classes.

## Counting distinct multiples without collisions

Put $V=V_m(N)$ and $E=\#\{n\le N:t_n\ge m\}$. Each class has $e\le E$
because its pairs of indices are disjoint. At a step with multiplier
$T$ all smaller positive multiples of that base have appeared, and
the step itself adds the last one. Thus $V\ge\lfloor T/m\rfloor$
(the bound is trivial if $T=1$).

For each base $b$ with peak multiplier $T_b\ge m$, all the numbers

$$bmj^2,\qquad 1\le j\le\lfloor\sqrt{T_b/m}\rfloor$$

have occurred. These witnesses are distinct across bases as well as within
each base. Divide by $m$ and recover $b$ as the squarefree part. Summing
over those bases and using the fact that their multipliers never repeat
for the same base gives

$$E\le\sum_b T_b\le 2\sqrt{Tm}\sum_b\lfloor\sqrt{T_b/m}\rfloor
\le 2\sqrt{Tm}\,V.$$

Now $T<m(V+1)$, so $P=O_m(V+1)$ and $E=O_m((V+1)^{3/2})$.
Adding the three class bounds yields $N-2=O_m((V+1)^{5/2})$ as claimed.

## Reproduction

Run from the repository root with the [published b-file](https://oeis.org/A362889/b362889.txt).

```sh
curl -fsS https://oeis.org/A362889/b362889.txt -o .oma/a362889.txt
bash scripts/capped.sh python3 problems/a362889/check.py .oma/a362889.txt
```

All 10,000 terms matched. For $m=6$, 4,731 multipliers reached 6,
the construction produced 783 distinct witnesses and 1,844 terms were
multiples of 6. The first missing number was 163.
