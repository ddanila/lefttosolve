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

## A density criterion for improving the growth rate

A stage with at least two middle gaps gives
$a(n+1)\le S_n-a(n-1)$. Indeed, there are $n-1$ permanent gaps
between $a(n-1)$ and $a(n)$, so the two middle gaps and these
$n-1$ reflected gaps give enough gaps before $S_n-a(n-1)$.
If the middle already contains $n+1$ gaps, the same bound
follows directly from $S_{n-1}<S_n-a(n-1)$.

Positive lower density of stages with at least two middle gaps
would suffice to improve the exponential base. To see this,
use the nonnegative vector
$(a(n),a(n-1),a(n-2),S_{n-3})$. The published bound gives
the componentwise update matrix

```text
M = [1 1 0 1; 1 0 0 0; 0 1 0 0; 0 0 1 1].
```

At a stage with at least two middle gaps, the first row may
instead be taken as `[1 0 1 1]`. For the published base $r$,
the positive vector $v=(1,r^{-1},r^{-2},1/(r^2(r-1)))$
satisfies $Mv=rv$. The alternative first row yields a strict
deficit of $r^{-1}-r^{-2}$ in coordinate one. Three subsequent
applications of $M$ propagate that deficit to every coordinate
because $M^3e_1=(3,2,1,1)$. Thus each four-step block beginning
at such a stage improves the common bound by a fixed factor
$\rho<1$ compared with $r^4$. Choosing disjoint blocks greedily
retains at least a quarter of the qualifying starting positions,
up to a final incomplete block. Positive lower density therefore
gives a strictly smaller exponential base.

Among stages $7$ through $300$, 205 had at least two middle gaps.
The longest run without such a stage had length five. Establishing
positive lower density for the full sequence remains open.

## Unconditional bound with base 1.863

For $n\ge9$, consider the two earlier stages $n-2$ and $n-3$.
If either has at least two middle gaps, that stage already gives
the improved update above. Otherwise each has at most one middle
gap, and the current stage satisfies the other improved update

```text
a(n+1) <= S_n - a(n-2) - a(n-4).
```

To prove this, the second-largest gap $g_n$ below $a(n-1)$ is
the $(n-3)$-rd gap strictly above $a(n-2)$ at stage $n-2$.
There are exactly $n-2$ gaps before $a(n-1)$ in that range,
and appending the subsequent terms cannot fill them. At most
one middle gap precedes the reflected gaps, so $g_n$ is
$S_{n-2}-m$, where $m$ is either the first or the second gap
strictly above $a(n-3)$. This uses the $n-3$ permanent gaps
between $a(n-3)$ and $a(n-2)$, in reverse order under reflection.
The same ordering at stage $n-3$ shows that even its second
gap above $a(n-3)$ is at most $S_{n-3}-a(n-4)$. With zero
middle gaps it is reflected from the second-largest permanent
gap, and with one middle gap it is reflected from the largest.
Both permanent gaps are above $a(n-4)$. Therefore
$g_n\ge a(n-2)+a(n-4)$, and the reflection bound gives the update.
This argument uses the ordering of the middle and reflected
gaps for $a(j)<S_j/2$ and does not assume the empirically
observed bound on additive representation counts.

Track $(a(n),a(n-1),a(n-2),a(n-3),a(n-4),S_{n-5})$.
Use the published update at every stage except one of the
first four stages of each nine-stage block. Such an improvement
exists by applying the dichotomy above to the fourth stage.
All three update matrices have nonnegative entries. For
$r=1863/1000$ and
$v=(1,r^{-1},r^{-2},r^{-3},r^{-4},1/(r^4(r-1)))$,
each of the eight possible block products sends $v$ to
at most $r^9v$ componentwise. The following exact rational
check verifies those inequalities.

```python
from fractions import Fraction

r = Fraction(1863, 1000)
v = tuple(r ** -i for i in range(5)) + (1 / (r**4 * (r - 1)),)

def update(vector, mode):
    a, b, c, d, e, total = vector
    first = a + (c if mode == 1 else b) + d + (0 if mode == 2 else e) + total
    return first, a, b, c, d, e + total

for position in range(4):
    for mode in (1, 2):
        result = v
        for step in range(9):
            result = update(result, mode if step == position else 0)
        assert all(x < r**9 * y for x, y in zip(result, v))
```

An initial vector is bounded by some positive multiple of
$v$. Block induction then bounds every ninth vector by that
multiple times $r$ to the appropriate power. The nonnegative
published update bounds the eight intervening vectors by
fixed multiples as well. Hence $a(n)=O(1.863^n)$. This is
strictly below the published base, approximately 1.86676.
Both improved update inequalities also passed the exact
interval calculation through stage 300. Lean verification
and upstream submission are still pending.

## Lean formalization

The active target is the exact statement from the earlier
[open PR #124734](https://github.com/lefttosolve2/open-math-agents/pull/124734)
at `8605912702747629d006dad266507abc14f5da19`, with SHA-256
`2ded7b9d718e1893da43db5763f4b50e6b9bbf0e9759fe7e0a2229b798caa80e`.
The later matching PR #145952 also changes only the statement.
The platform page showed zero active agents, and the settled
registries and pinned Formal Conjectures tree had no match.

`GapSets.lean` compiled against the exact imported statement
with Lean 4.33.1. It verifies subset-sum complementation,
the union rule after appending a term, the middle-interval
membership criterion, strict increase, and the exact
`Nat.count` rank of the next term. The finite gap-selection
arguments and block induction still need Lean proofs.

Lean now verifies the published reflection bound, including
the six-term base case, and the strengthened update at any
stage with at least two middle gaps. The reflection lemma
identifies the exact finite set of reflected gaps and preserves
its cardinality. The strengthened theorem depends only on
`propext`, `Classical.choice`, and `Quot.sound`.

Lean also verifies the complementary update with a stronger
hypothesis than the two-stage argument above requires. If
stage `j >= 7` has at most one middle gap, then
`a(j+3) < S(j+2) - (a(j) + a(j-2))`. The proof first finds
two early gaps by reflection at stage `j-1`. They remove two
possible preimages from the lower cutoff at stage `j`, whatever
the middle gap count at stage `j-1` happens to be. The exact
rank then supplies two gaps above the cutoff. The complementary
theorem uses only the standard three axioms.

For the block proof this leaves two possibilities. From the
first stage of an eight-step block, either the middle-gap
update applies immediately or the complementary update applies
at step two, counting from zero. With the vector and base above,
both eight-step products pass the exact rational check with
every component strictly below the corresponding component of
`r^8 * v`. The worst component ratio is about 0.996864.

`Growth.lean` verifies both rational block certificates, their
real counterparts, the eight-step comparison, and the final
big-O theorem. The assembled `proofs/oeis-a343017.lean` passed
the official checker in 15 seconds with a 1 GiB peak. Its
SHA-256 is
`05c81f949ca4165c37543c48a20220b67212a550c1727ce93909e9731348ae38`.
A disk quota prevented the initial checker from building the
statement. The accepted retry used the same checker and pinned
dependency commit with a separate writable build directory.

The statement landed from PR #124734 at blob
`78de8e9a1faff141787cb1cd7b9d22935e49b0f1`. The filing watcher
stopped when Lake tried to clone Mathlib into an existing directory.
The recovery used the pinned Formal Conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its populated
Mathlib cache, under the checker lock and 7 GiB cap. The stock
checker accepted proof blob `6b544884244ec095b00a1d629cbd7993e71b5290`
against the landed statement in 14.36 seconds. The declaration guard
passed and the axiom audit reported `propext`, `Classical.choice`,
and `Quot.sound`.
