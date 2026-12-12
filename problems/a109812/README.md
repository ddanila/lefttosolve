# A109812 · Counting exits from a binary interval

The missing [R2.H1](https://github.com/lefttosolve2/open-math-agents/pull/166502)
asks for a constant $C$ such that the first appearance of $2^k$ in
[the greedy sequence](https://oeis.org/A109812) has index at least $2^k/C$.
The [almost-linear argument by @koganei](https://github.com/koganei/open-math-agents/tree/8ac1476f5f6cb28653256ac78a241ef66122428d/research/oeis-a109812-almost-linear)
uses a distinct predecessor for each term in a right half. Here is a
counting refinement at the top split and an obstruction to using it alone.
These are paper arguments.

## Exact exit count

Prepend 0 to the sequence and stop after any finite number of terms.
Identify integers with their sets of occupied binary positions. Every
prefix is closed under subsets. Indeed any proper submask of a newly
chosen term was smaller and also disjoint from its predecessor, hence
was already present. The initial 0 handles the empty subset.

Fix $D=2^j$ with $j\ge1$. Let $L$ be the visited masks below $D$ and
write $\bar x=D-1-x$ for complementation on these $j$ positions. Then

$$
\#\{i:a_i<D\le a_{i+1}\}
+ [a_{\rm last}<D\text{ and }\overline{a_{\rm last}}\in L]
=\frac12\#\{x\in L:\bar x\in L\}.
$$

Only transitions wholly in the prefix are counted. After a low term $x$,
the low candidates disjoint from it are exactly the subsets of $\bar x$.
All are used precisely when $\bar x$ is already present at that point.
This happens once per completed unordered pair, at the later endpoint.
The indicator accounts for the missing transition at the end.

Stop just before the first $2D$. No larger value occurs earlier, since
$2D$ would have been available at the first crossing. Write $U$ for the
visited terms in $[D,2D)$ with their leading bit removed. No two such
terms can be adjacent. Thus the transition count equals $|U|$, giving

$$
|U|\le \tfrac12 |L\cap\bar L|\le |L|^2/(2D).
$$

The second bound follows by negative correlation of a decreasing and an
increasing event under uniform independent bits. In addition, the entire
prefix has exactly **one** complementary pair on $j+1$ bits, by the exit
count at threshold $2D$. Equivalently $|U\cap\bar L|=1$.

## Why this information is insufficient

For any positive $r$ take $j=3r$ and partition the low positions into
three sets $A,B,C$ of size $r$ each. Write $\mathcal P$ for the power set.
Consider the synthetic profile

$$
L=\mathcal P(A\cup C)\cup\mathcal P(B\cup C),
\qquad U=\mathcal P(A).
$$

It is subset closed, including across the leading bit. The completed
low pairs are precisely $A\cup S$ paired with $B\cup(C\setminus S)$
for $S\subseteq C$. Hence $|L\cap\bar L|/2=2^r=|U|$, as required
when the last term is high. Only $A$ in $U$ has its complement in $L$.
But the total size is $2\cdot 4^r$, a fraction $2^{-r}$ of the full
interval. Thus even both exact counts and subset closure permit arbitrarily
small densities. This profile is not claimed to arise from the greedy
sequence. A proof still needs information such as the order of the exits
or constraints across further splits.
