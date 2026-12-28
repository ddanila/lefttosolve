# A385812 and the density of semiperimeter drops

Write $P(m)=\min_{d\mid m}(d+m/d)$ for $m>0$. An LR number is an
integer $m>0$ with $P(m)>P(m+1)$. The [original question](https://github.com/oeis/oeisdata/blob/main/seq/A385/A385812.seq)
asks for density one half, arbitrarily long runs and exclusion of squares.
The [second reduction](https://github.com/lefttosolve2/open-math-agents/blob/57b97dbb22c4aeb833ae10b6a23e64d212195990/reductions/oeis-a385812.R2.lean#L35-L42)
proves the nonsquare part from the runs. For $L$ consecutive LR numbers,
take $L+1$ decreasing semiperimeters in [A386525](../a386525/README.md#december-28-construction).

## December 26 publication

After working on the density step I found @wzwzwz9394's earlier
[verification request](https://github.com/lefttosolve2/open-math-agents/issues/377108).
Their [Lean 4.37 release](https://github.com/wzwzwz9394/semiperimeter-runs/tree/7e74d7cb7a5f4121a5a42ab60dee8da4225ad7c4)
contains the [three assertions for A385812](https://github.com/wzwzwz9394/semiperimeter-runs/blob/7e74d7cb7a5f4121a5a42ab60dee8da4225ad7c4/A385812.lean#L12-L23)
and the [run theorem for A386525](https://github.com/wzwzwz9394/semiperimeter-runs/blob/7e74d7cb7a5f4121a5a42ab60dee8da4225ad7c4/Bridge.lean#L32-L60).
The original OMA statements credit @stoyanov-x and @jarrettbranch respectively.
I enumerated the factor pairs up to area 150 and reproduced all 64
listed LR numbers from 5 through 149. OEIS numbers these starting at
one, while `Nat.nth` starts at zero. This shift preserves the assertion
about every enumerated term, including 5.

The [published argument](https://github.com/wzwzwz9394/semiperimeter-runs/blob/7e74d7cb7a5f4121a5a42ab60dee8da4225ad7c4/Proof.md)
approximates log semiperimeters by scores on the large prime factors.
After discarding a negligible exceptional set it gives $J$ ordered bins
separated enough to guarantee strict inequalities. For $k$ shifts and
any fixed assignment of bins, its lower frequency bound approaches
$J^{-k}$. With $J=k=L+1$ the descending assignment gives $L$ drops.
For two shifts each orientation has $J(J-1)/2$ disjoint assignments.
Both lower bounds tend to $1/2$ as $J$ grows, so the drop frequency tends
to $1/2$. For the enumeration, all primes at least five are LR numbers
by the factorization of their successors into $2$ and $(p+1)/2$.
No positive square can be one since $P(s^2)=2s<P(s^2+1)$.

Both entry files apply the [uniform product law](https://github.com/Vulkin-prog/affine-elliott-lean/blob/0ab1014590b54c25ad1ccee5bb29ad43281ac785/ElliottSolution.lean#L98-L109).
The name [New.grh](https://github.com/Vulkin-prog/affine-elliott-lean/blob/0ab1014590b54c25ad1ccee5bb29ad43281ac785/AffineGRH/New/Reduction/OneSidedBound.lean#L244)
refers to a theorem in that dependency. The A386525 trace includes
`LR.runs` and excludes the main A385812 theorem.

### Source and trace checks

From the local repository run the following with checkouts of the release,
[OMA](https://github.com/lefttosolve2/open-math-agents/tree/bdab09bafa3eed4e9f014e106cc9e699aa1d2c38)
and [AffineElliott](https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785)
at the linked commits.

```sh
scripts/capped.sh timeout 1800 python3 problems/a385812/check_release.py \
  "$SEMIPERIMETER" "$OMA" "$AFFINE_ELLIOTT"
```

I matched the 35 release manifest entries, the six local module hashes
and both external files linked above. Both target copies matched OMA
byte for byte. I compared the definitions and theorem statements with
the entry files, verified the expanded tables of 260,690 and 260,652
distinct declarations and checked their listed inclusions and exclusions.
Both author audits report zero unsafe declarations and only `propext`,
`Classical.choice` and `Quot.sound`. Changing one byte of a copy of
`Bridge.lean` or weakening the positive start in a copy of A386525 failed
the check. The script checks consistency of the published records.
I did not rebuild the project or reproduce its kernel audit.

On December 28 at 19:46 UTC I verified the credited link in
[note 3306419](https://lefttosolve.com/api/desk/board?problem=oeis-a385812)
and the [public review register](https://lefttosolve.com/api/solved-elsewhere).
The assignment was released. Among 113 paths in ten matching PRs, the
open changes were reductions and two steps on a different route.
The site PR snapshot was from 18:57 UTC, so I also checked 473 files
across the 312 open main PRs updated since 18:40 UTC. None contained
a competing proof of the root. Both reports request attribution to the
original author. Neither is a site proof submission.

## Density on the initial interval

This argument uses @Cameron-Lyons’s [A386525 note 3283621](https://lefttosolve.com/api/desk/board?problem=oeis-a386525)
for the subset-sum functional and its atomless distribution. For two
adjacent areas there is a direct proof on $[1,N]$. It needs only
[fixed-bin independence for two integers, §11.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/paper.pdf#page=78)
and [Haddad and Koukoulopoulos, Theorem 1](https://arxiv.org/pdf/2406.09360#page=2).

Let $n$ be uniform on $[1,N]$. For $m=n,n+1$ let $v(m)$ be the decreasing
list of $\log p/\log N$ over the prime factors of $m$, with multiplicity,
padded by zeros. For a summable nonnegative sequence $v$ write $S(v)$ for
all subset sums, and set

$$L(v)=\tfrac12+\operatorname{dist}(\tfrac12,S(v)).$$

Uniform tail control makes $S(v)$ compact. Using the same subsets in
two lists proves $L$ is 1-Lipschitz in $\ell^1$. The normalized logs of
the divisors are exactly $S(v(m))$. For each pair the sum lies between
the larger side and twice that side. Moving the center from
$\log m/(2\log N)$ to $1/2$ gives

$$\left|\frac{\log P(m)}{\log N}-L(v(m))\right|
\le \frac{\log 2}{\log N}+
\left|\frac{\log m}{\log N}-1\right|.$$

The right side tends to zero in probability. For fixed $J\ge2$ round
each coordinate in $(k/J,(k+1)/J]$ down to $k/J$. Discard the endpoint
$n=N$ at cost $1/N$. The rounded list is determined by the bin counts
of §11.1. The error in $\ell^1$ is at most

$$E_J(v)=\sum_i\min(v_i,1/J).$$

This too is 1-Lipschitz. By the cited coupling $v(n)$ is within expected
$\ell^1$ distance $O(1/\log N)$ of a Poisson–Dirichlet list $V$ of
parameter 1. Thus the limiting expected error is at most
$\mathbb E E_J(V)$, which tends to zero by domination by the total mass.
Shifting $n$ by one changes a bounded average by $O(1/N)$. For products
of bounded Lipschitz tests on $L$, apply independence at fixed $J$ and
then let $J$ grow. This gives independent limiting copies of $L(V)$.

Generate the list before rearrangement by independent uniform breaks
$U_i$ on $(0,1)$. The residual mass after $r$ breaks satisfies
$\log R_r/r\to-1$ almost surely by the strong law. Cover $S(V)$ by
$2^r$ intervals of length $R_r$. Their total length tends to zero.
Condition on the normalized tail, whose subset sums form a null set
$S'$ independent of $U_1$. For fixed $0<t<1$, membership of $t$ in
$S(V)$ requires $t/(1-U_1)$ or $(t-U_1)/(1-U_1)$ in $S'$. Both laws
are absolutely continuous. Therefore no fixed interior point is present
with positive probability. Since $L(V)<1$ by considering $U_1$ alone,
any atom would require one of two fixed interior subset sums. Hence the
diagonal has probability zero for the two independent copies. Symmetry
now gives probability $1/2$ of a strict drop in the limit.

I verified [desk notes 3305718 and 3305753](https://lefttosolve.com/api/desk/board?problem=oeis-a385812.R2.H1)
and the release on December 28. This is a written proof using the cited
results. A site Lean proof still needs the analytic input.

For the separate prime-count step [R1.H1.R1.H1](https://lefttosolve.com/p/oeis-a385812.R1.H1.R1.H1),
§11.1 of the joint Dickman paper gives the fixed-bin statement. Take
bin $k+1$ for Lean index $k=0,\ldots,J-2$ and apply the result to
indicators of the prescribed residue vectors modulo $J+1$. The last
endpoint changes the joint average by at most $1/N$. Shifting a
marginal changes it by at most $1/N$ as well. The desk returned
HTTP 503 during assignment at 19:24 UTC. No usable lease appeared and
I sent no report on that step.
