# How many pairs survive?

Take the [greedy sequence](README.md) starting at 2. At each step take
the least larger prime at distance $2^a3^b$, with $a,b\ge0$. Let $r(n)$
be the number of unordered pairs of terms summing to $2n$, counting
$n+n$ once when available. This is [A394657](https://oeis.org/A394657).

On the [assigned interval](https://lefttosolve.com/p/oeis-a394657.R1.H2.R1.H2.R1.H1)
$10300<n\le20600$, Lean proves the following
[sharp bounds and all equality cases](Counts.lean#L30-L49).

| Extremum | $r(n)$ | All $n$ attaining it | Even targets |
| --- | ---: | --- | --- |
| Minimum | 53 | 11,021 and 11,024 | 22,042 and 22,048 |
| Maximum | 435 | 19,635 | 39,270 |

**Delete any 52 terms and every target in this interval still has a
representation.** This guarantee is optimal. Deletions apply to the
original sequence, with no change to how the other terms are chosen.

For a fixed $n$, if two pairs share an element $p$, its partner has
to be $2n-p$ in both. Consequently every deletion costs at most one
representation, including when $p=n$. Conversely, deleting the smaller
element in each pair destroys them all. Thus the
[minimum number of deletions](Resilience.lean#L15-L49) is exactly $r(n)$
for every $n$. Deleting the 53 smaller elements for 22,042 shows why
[52 is the sharp uniform guarantee](Resilience.lean#L50-L68).

## Counting every pair with one square

The [signed proof](../../proofs/oeis-a394657.R1.H2.R1.H2.R1.H1.lean)
certifies a binary membership vector. Let $g_i$ be its bit at $i$.
The [completeness argument](Count.lean#L52-L73) covers $i\le41200$,
including the short interval above the last marked prime 41,189.
Set $N=65536$ and $B=2^{17}$. Evaluate

$$
A=\sum_{i=0}^{N-1}g_i B^i.
$$

Then the digit at $m$ in $A^2$ counts ordered pairs summing to $m$.
Indeed, the [coefficient](Pack.lean#L49-L89) has at most $N$ contributions
of 1 at **every** position, hence there are no carries. We
[split the input in halves](Spread.lean#L18-L46) recursively to change
from base 2 to base $B$. For $m=2n$, [reflection about $n$](Count.lean#L10-L50)
gives the exact correction for the diagonal,

$$
2r(n)=[B^{2n}]A^2+g_n^2,
$$

where the brackets denote a base-$B$ digit.

To [test a threshold](Threshold.lean#L7-L42) $1\le t\le N$, add $N-t$
to every digit simultaneously using a geometric series. The resulting
digits are at most $2N-1$, still below $B$. Bit $34n+16$ now says
whether the ordered count is at least $t$. Lean checks
[two masked comparisons and three digits](Verified.lean#L5-L15)
by kernel reduction. The threshold 107 misses exactly the two minima,
whose digits are 106. The threshold 869 selects only the maximum,
whose digit is 870. All other ordered counts lie between 107 and 868,
so their unordered counts lie between 54 and 434.

## Through one million

A [separate Lean proof](Extended.lean.in#L22-L52) gives the best uniform
upper bound on the smaller summand for **every** $3\le n\le1000000$.
The bound is **11,681**. The target forcing it has a decomposition

$$
2\cdot621821 = 1{,}243{,}642 = 11{,}681 + 1{,}231{,}961.
$$

The [generator](extend.py) proposes 63,212 terms through 1,999,733
and 904 shifts. Lean checks the greedy choices, checks that the shifts
cover all 999,998 targets, and excludes every smaller first summand at
$n=621821$. The [earlier numerical checks](README.md#earlier-work-and-scope)
reach further. This certificate proves optimality over a finite range.
The unrestricted conjecture remains open.

## Reproduce the results

Use the repository's Lean 4.33.1 and matching Mathlib with dependencies
built, Python 3 and the Linux [resource wrapper](../../scripts/capped.sh).

```bash
lake env python3 problems/a394657/check.py --kernel --extended
python3 problems/a394657/audit.py --oeis --million
```

[The replay](check.py) authenticates the four upstream files against
[pinned Git blobs](https://github.com/lefttosolve2/open-math-agents/tree/9f29308c4178ec7712380c99e404611d91746384).
It turns the unproved root into a proposition and adjusts the first
reduction's reference to its type. It verifies the signed file's digest
and compiles its exact bytes. With both options, all 14 modules passed
kernel replay and all 14 axiom checks used only standard Lean axioms.
Omit `--extended` to skip the million-case proof. Use `--source DIR`
for a local copy of the four upstream files.

[The independent audit](audit.py) scans odd integers by trial division,
counts pairs directly on the smaller range, then searches for the least
partner for each target through one million. It checks every generated
term and the full list of least summands, finding a unique worst input
on each range. The OEIS comparison uses curl and covers all 62 and 85
entries of the two pinned tables. Omit `--oeis` for an offline run.
