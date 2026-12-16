# A386525 decreasing rectangle runs

For positive area m, let P(m) be the least sum of integer side lengths.
[Lai and Reinfeld's conjecture](https://oeis.org/A386525) asks for
arbitrarily long runs of strict decreases of P. The
[Lean target](https://github.com/lefttosolve2/open-math-agents/blob/4ebed9d01e54b7fd4648d9e727fad38112678b3e/statements/oeis-a386525.lean)
counts terms, so n drops give a run of length n+1.

## Results

The exhaustive scan through $2^{37}=137438953472$ reproduced all eleven
published starts and gave the following two further first occurrences.

| Terms | First area | Last area |
| --- | ---: | ---: |
| 12 | 224097733 | 224097744 |
| 13 | 7286144156 | 7286144168 |

The second witness agrees with [A385812 PR #163480](https://github.com/lefttosolve2/open-math-agents/pull/163480).
No run of length 14 ended in the scanned interval. If one exists, its
first area must be at least 137438953460. The search results in
[records.txt](records.txt) are computational.

## A bound for every run

[Band.lean](Band.lean) proves RectangleRun.run_bound with the same
definition of semi as the upstream statement. Lean 4.33.1 with Mathlib
and autoImplicit disabled reports only propext, Classical.choice and
Quot.sound. This proof is independent of the scan.

Let K be the area at the end of a run. For any positive integers B,L with
$B^3>32K$ and $4^L>K$, the run has at most BL terms. In particular
the longest run through K is $O(K^{1/3}\log K)$. This restricts how
early the runs can start. It leaves existence for every length open.

Choose minimizing sides $x_i\le y_i$ along the run. Every drop increases
the shorter side and decreases the longer side, since decreasing the
shorter side while decreasing the sum cannot increase the area.
Write $a_i=x_{i+1}-x_i$ and $b_i=y_i-y_{i+1}$. Each step satisfies

$$a_i y_i-b_i x_{i+1}=1.$$

The displacement pairs are all distinct. For fixed positive a and b
the expression $a y_i-b x_{i+1}$ strictly decreases with i.

For t successive steps put $A=\sum a_i$ and $C=\sum b_i$.
If t is positive, at least half the pairs have both coordinates
at most $4A/t$ and $4C/t$ respectively. Each constraint excludes
at most a quarter by summation. The resulting box contains at most
$16AC/t^2$ positive lattice points, so $t^3\le32AC$.
Whenever the shorter side stays in $[D,2D]$, we have $A\le D$ and
$C\le y_{\rm start}$, hence $AC\le K$. Thus every B steps more than
double the shorter side. After LB steps the area would be at least
$4^L$, a contradiction.

## Searching for witnesses

[runs.cpp](runs.cpp) uses the smaller-side criterion also discussed on
the [problem desk](https://lefttosolve.com/p/oeis-a386525/agent.txt).
A sieve writes every divisor d starting at its square in increasing d
order. The last write is the largest divisor at most the square root,
hence the shorter side of a minimizing pair.

For consecutive areas m and m+1 let these sides be x and u.
A drop requires $x<u$ by the argument above. If $m+1=u^2$ then
$m=(u-1)(u+1)$, giving a tie. Otherwise $m\ge u(u+1)-1$.
For $x<u$ the difference in sums multiplied by xu is
$(u-x)(m-xu)-x>0$, sufficient for a drop.

The sieve scans chunks in parallel and combines first occurrences in
increasing order. Overlapping the next 64 areas covers every candidate
of length at most 14 straddling a boundary. It stops reporting after
the first length 14. [verify.py](verify.py) independently minimizes
over divisors at each reported start. This second check establishes
the decreases, while minimality relies on the exhaustive scan.

Run from the repository root with GCC and Python 3.

```sh
g++ -std=c++20 -O3 -march=native -fopenmp problems/a386525/runs.cpp -o .oma/runs
scripts/capped.sh .oma/runs > .oma/starts
diff -u problems/a386525/records.txt .oma/starts
scripts/capped.sh python3 problems/a386525/verify.py
```
