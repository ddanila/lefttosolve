# A382261 and prime generators for exponents above 4/3

For fixed real $c>4/3$, let $G_c$ consist of positive $x$ for which
$\lfloor x^{c^n}\rfloor$ is prime for every integer $n\ge1$.
The following paper argument gives continuum many such $x$, even above
any prescribed bound, and a least member of $G_c$. The golden ratio
specializes this to the upstream [A382261](https://oeis.org/A382261)
statement (blob 0d1a9a5e22ae7d3892d2f017909151d181312587).
It does not identify any digits of the [least base](https://oeis.org/A382260).

This extends the breadth argument in desk note #1754538 by
@sunidhiashtekar. The infimum argument follows @ryouiki, note #1241802.
The changes here are the parameter range and keeping two disjoint families
at every step. No priority claim is intended.

## The analytic input

Use [Matomäki, Prime-representing functions, Lemma 10, p. 313](https://users.utu.fi/ksmato/wp-content/uploads/sites/1432/2025/04/Primerepfunc.pdf#page=7).
For fixed $0<\gamma<1$ and $\epsilon>0$, among disjoint intervals
$[m,m+m^\gamma]$ with integral $m$ contained in $[Y,2Y]$, at most
$O(Y^{5/4-2\gamma+\epsilon})$ have fewer than
$d m^\gamma/\log m$ primes in $(m,m+m^\gamma]$ for a fixed sufficiently
small $d>0$ and all sufficiently large $Y$.

Take $\gamma=1-1/c$. Then

$$
c(5/4-2\gamma)=2-3c/4<1.
$$

Choose $\epsilon>0$ small enough and $0<b<1$ so that
$c(5/4-2\gamma+\epsilon)<b$. At the golden ratio, for example,
$\epsilon=1/100$ and $b=9/10$ work.

## A family can split into two

Suppose $S$ contains at least $X^b$ primes in $[X,2X]$ for large $X$.
For each such prime $p$, put $m=\lceil p^c\rceil$. Then

$$
m+m^\gamma+1 < (p+1)^c.
$$

Indeed $m-p^c<1$, $m^\gamma/p^{c-1}\to1$ and
$(p+1)^c-p^c\ge c p^{c-1}$. The factor $c>1$ permits equality
$\gamma=1-1/c$ in the choice of exponent. Thus these intervals are
disjoint. Each prime child $q$ they supply satisfies
$p^c\le q$ and $q+1<(p+1)^c$, and has only one possible parent.

All intervals lie in $[X^c,3^c X^c]$. Cover this with a fixed number of
consecutive dyadic blocks beginning at $X^c$. Discard the at most one
interval crossing the interior boundary between each two adjacent blocks.
By the analytic input only $o(X^b)$ other parents fail to supply
$\gg X^{c-1}/\log X$ children each. Some block $[Z,2Z]$ therefore
contains $\gg X^{b+c-1}/\log X$ distinct children. This exceeds
$2\lceil Z^b\rceil$ eventually since $Z\asymp X^c$ and

$$
b+c-1-cb=(1-b)(c-1)>0.
$$

Split those children into two disjoint families of at least $Z^b$
primes each. Each family satisfies the original hypothesis at a larger
scale. All constants are uniform in the choice of family.

## Infinite paths and leastness

The prime number theorem supplies the initial family at arbitrarily
large $X$. Repeat the split on each family. Any infinite binary sequence
selects a nested ancestry of families. For this sequence there are
arbitrarily long finite chains, since each prime at each later level has
a parent in the preceding selected family. Finite branching gives an
infinite chain by König's lemma, adding a common root for the first family.
This step matters because an individual parent may have no descendants.

Index that chain from $p_1$. The compact intervals

$$
[p_n^{1/c^n},(p_n+1)^{1/c^n}]
$$

are nested. Every next upper endpoint is strictly below the previous one.
Any common point therefore has the required floors, including when a
lower endpoint is attained. Two binary sequences that diverge require
different prime floors at their first divergent level. This gives
continuum many generators, all at least $X^{1/c}$.

Finally $a=\inf G_c\ge1$. For each fixed $n$, continuity gives a right
neighborhood of $a$ where $x^{c^n}<\lfloor a^{c^n}\rfloor+1$.
Monotonicity bounds the power below by $a^{c^n}$ there. Some generator
lies in that neighborhood including its left endpoint, so the floor at
$a$ is prime. This holds for every $n$, proving leastness.

## Verification boundary

Run the following from the repository root.

    scripts/capped.sh python3 problems/a382261/check.py

The script verifies the strict child inequalities for 5, 17, 101, 1753,
177239 by bounding the golden ratio between rational numbers and clearing
exponents. This checks only a finite example. There is no assertion that
this prefix extends. For a Lean submission the main obstacle is a checked
prime-poor interval bound. The wiki search found no proof of that input.
The branching argument above also remains to be formalized.
