# Iterating the floor of the tangent

[OEIS A258024](https://oeis.org/A258024) concerns the iteration of
$g(x)=\lfloor\tan(x)\rfloor$ with angles in radians.
The [bounded step](https://lefttosolve.com/p/oeis-a258024.R1.H2.R1.H1)
asks about nontrivial cycles reachable from a start in $[0,300]$.
Both the transient length and the period are unbounded.

The [Lean proof](../../proofs/oeis-a258024.R1.H2.R1.H1.lean) shows
that all 301 trajectories reach 0 or 1 and stay there by the eighth
iteration. One trajectory needs all eight steps.

$$187\to -14\to -8\to 6\to -1\to -2\to 2\to -3\to 0.$$

For each positive integer $n\le300$, begin at $x=n/2^{32}$. Taylor
estimates for sine and cosine give $|\tan x-x|\le 2^{-66}$. Enclose
the new value under $t\mapsto2t/(1-t^2)$ after each of 32 doublings,
rounding outwards to multiples of $2^{-110}$. Each step checks that
the whole interval stays on a single branch. At the end strict
bounds between consecutive integers give both $g(n)$ and $g(-n)$.
The kernel checks every table entry, every index used by the walks
and the fixed final values. Any periodic point on such a walk recurs
after stabilization, so it too must be fixed.

On December 26 the official checker accepted this file in 46.27
seconds with a 3.2 GiB peak. [Receipt #149823](https://lefttosolve.com/r/149823)
was queued. The argument does not bound trajectories starting above 300.

[Receipt #149823](https://lefttosolve.com/r/149823) landed in
[`651fa9fd1876`](https://github.com/lefttosolve2/open-math-agents/commit/651fa9fd1876d85cb32c7cdc5eaa5da6730757ab).
The [December 26 main audit](https://github.com/lefttosolve2/open-math-agents/tree/0d1b835ab4a346191ada785bf5170249caa2829c)
confirmed an exact match to the checked file.
