# The square-index ratio falls below 4 infinitely often

Write $p_n$ for the $n$th prime, starting at $p_1=2$. Daniel Tisdale's
[OEIS A161846](https://oeis.org/A161846) and
[A161847](https://oeis.org/A161847) give the numerator and denominator of

$$
R_n = \frac{p_{(n+1)^2}-p_{n^2}}{p_n}.
$$

The first term is $5/2$. Every one of the next 16,382 terms is **above**
4 in our computation. Nevertheless, **infinitely many terms are strictly
below 4**. In fact we can guarantee many of them in every sufficiently
late block of a certain length. The
[Lean proofs](../a269043/Asymptotic/SquareRatio.lean) require no unproved
hypotheses. Whether $R_n$ tends to 4 pointwise remains open.

## Averages from either starting point

Let $A(n,h)$ be the mean of $R_n,\ldots,R_{n+h-1}$, and $M_n$ the mean
of $R_1,\ldots,R_n$. All logarithms are natural. There is a $c>0$ such
that for any integer $h$ in the range

$$
n\exp(-c\sqrt{\log n})\le h\le n,
$$

we have, uniformly in $h$,

$$
A(n,h) = 4+\frac{4+2\log 2-2\log\log n+o(1)}{\log n}.
$$

The same expansion holds for $M_n$. In particular both averages converge
to 4 and are eventually strictly below it. The error inside the numerator
tends to zero. The statement even covers $h=\lceil n/(\log n)^B\rceil$
for any fixed $B>0$. It gives no effective starting index.

For each fixed $0<a<2/3$, every sufficiently late block in this range
satisfies

$$
\#\{n\le k<n+h : R_k<4\}> a\,h\,\frac{\log\log n}{\log n}.
$$

For comparison, [@kumagi's reduction](https://github.com/lefttosolve2/open-math-agents/pull/429104)
shows that a pointwise limit, if it exists, must be 4 and proves infinitely
many $R_n<4+\varepsilon$ for every $\varepsilon>0$. The negative second
term here allows an actual strict comparison with 4. We make no priority
claim about the underlying analytic number theory.

## How the proof works

1. **Get the constant term at a prime rank.** Use the
   [Tau Ceti prime number theorem](https://github.com/TauCetiProject/TauCeti/blob/20ae8a5501ee5723520886dcce0052971b6901a7/TauCeti/NumberTheory/NthPrime.lean#L46-L72)
   to obtain $\log p_i=\log i+\log\log i+o(1)$. Averaging over the first
   $n$ primes gives $\theta(p_n)/n$. The mean of $\log i$ is
   $\log n-1+o(1)$ and that of $\log\log i$ is $\log\log n+o(1)$.
   For the latter, bound the difference on a tail by an arbitrarily small
   multiple of $\log(n/i)$, whose mean is at most 1. The finite head
   contributes $o(1)$. Our [earlier work on A269043](../a269043/README.md)
   turns the [de la Vallée Poussin estimate](https://github.com/TauCetiProject/TauCeti/blob/20ae8a5501ee5723520886dcce0052971b6901a7/TauCeti/NumberTheory/Chebyshev/DeLaValleePoussin.lean#L59-L61)
   into a bound for $\theta(x)-x$. Thus $p_n/n=\log n+\log\log n-1+o(1)$.
   See [MeanLog](../a269043/Asymptotic/SquareRatio/MeanLog.lean) and
   [PrimeExpansion](../a269043/Asymptotic/SquareRatio/PrimeExpansion.lean).

2. **Replace the numerator by a sum of logs.** Define
   $D_n=(\theta(p_{(n+1)^2})-\theta(p_{n^2}))/p_n$.
   Each of the $2n+1$ new log primes lies between the logs of the
   endpoints. Both endpoints have log
   $2\log n+\log\log n+\log 2+o(1)$. Dividing by the expansion for $p_n$
   gives $\log n (D_n-4)+2\log\log n\to4+2\log2$.
   See [ThetaRatio](../a269043/Asymptotic/SquareRatio/ThetaRatio.lean).

3. **Cancel the endpoint errors.** Write $e_k=p_{k^2}-\theta(p_{k^2})$.
   Then $R_k-D_k=(e_{k+1}-e_k)/p_k$. The prime number theorem alone
   offers too little precision to bound this difference term by term.
   Summation by parts uses the decrease of $1/p_k$. The two endpoints
   and the total variation cost at most $2\max_{n\le k\le n+h}|e_k|/p_n$.
   For a suitable $c$ the exponential estimate bounds the total discrepancy
   by $2h/(\log n)^2$. Replacing $\log k$ by $\log n$ in the expansion
   costs $o(1)$ at the scaled precision since $n\le k\le2n$.
   See [Partial](../a269043/Asymptotic/SquareRatio/Partial.lean) and
   [Average](../a269043/Asymptotic/SquareRatio/Average.lean).

4. **Reach the first term.** Split a prefix at $\lceil n/2\rceil$.
   Apply the moving average estimate on the final block. A strong induction
   bounds the absolute remainder in the sum by $B_\varepsilon+\varepsilon n/\log n$. Shifting the start from 0 to 1 then gives the
   stated expansion for $M_n$.
   See [Global](../a269043/Asymptotic/SquareRatio/Global.lean).

5. **Convert the average deficit into a count.** The
   [Tau Ceti Brun–Titchmarsh bound](https://github.com/TauCetiProject/TauCeti/blob/20ae8a5501ee5723520886dcce0052971b6901a7/TauCeti/NumberTheory/SelbergSieve/BrunTitchmarsh.lean#L173-L176)
   gives $R_k>d$ eventually for every $d<1$. Indeed, an interval of
   length $d p_k$ for fixed $0<d<1$ contains at most $(2d+o(1))k$ primes,
   fewer than the required $2k+1$. Thus each term below 4 can account
   for at most $3+\varepsilon$ of the total deficit, while the deficit
   is asymptotic to $2h\log\log n/\log n$. This gives the factor $2/3$,
   without suggesting it is optimal.
   See [LowerBound](../a269043/Asymptotic/SquareRatio/LowerBound.lean)
   and [Consequence](../a269043/Asymptotic/SquareRatio/Consequence.lean).

## Reproduce the checks

This companion shares the pinned Lean 4.38.0-rc2 project used for A269043.
Use [the dependency setup there](../a269043/README.md#replay-the-quantitative-results).
From `problems/a269043/Asymptotic` run the following, keeping the same
Lake environment. The first target prepares an unchanged library dependency.

```sh
CAP_GB=16 ../../../scripts/capped.sh timeout 1800 lake build \
  TauCeti.NumberTheory.SelbergSieve.BrunTitchmarsh
../../../scripts/capped.sh timeout 1800 lake build SquareRatio
work=$(mktemp -d)
../../../scripts/capped.sh timeout 1800 lake env leanexport SquareRatio -- \
  SquareRatio.cipolla SquareRatio.moving SquareRatio.asymptotic \
  SquareRatio.cesaro SquareRatio.lower SquareRatio.many SquareRatio.dips_often \
  > "$work/proofs.jsonl"
../../../scripts/capped.sh timeout 1800 lake check \
  --from-export "$work/proofs.jsonl" --json
```

On January 2, 2027 the seven reports with all proof bodies loaded gave
only `propext`, `Classical.choice` and `Quot.sound`. A preliminary
`module`-mode report had also listed Mathlib's private `dist_nonneg'`
on three declarations. The root check now uses ordinary imports.
A separate replay of the 659,207,114-byte export through the Lean kernel
accepted the proofs and independently reported the same three axioms.
The export took 20.45 s and peaked at 6,681,072 KiB RSS. Replay took
71.08 s and peaked at 668,648 KiB RSS. Both ran under 7 GiB.

### Numerical check

From this repository root, with NumPy installed, run the following.

```sh
work=$(mktemp -d)
for i in 161846 161847
do
  curl -fsSL "https://oeis.org/A$i/b$i.txt" -o "$work/b$i.txt"
done
scripts/capped.sh timeout 1800 python3 problems/a161847/means.py \
  --files "$work/b161846.txt" "$work/b161847.txt"
```

The [segmented sieve](means.py) matched all 53 published numerators and
59 denominators. It reached $p_{268435456}=5750079047$. The minimum over
$2\le k\le 16383$ was $R_{190}=4620/1151$. Comparisons with 4 use integers.
The entries in the next table are lower bounds within $2\cdot10^{-12}$
of the respective means.

| $n$ | Mean from 1 through $n$ | Mean from $n$ through $2n-1$ |
|---:|---:|---:|
| 16 | 5.008509247741 | 4.705886613201 |
| 256 | 4.408051649652 | 4.244872822950 |
| 4096 | 4.173847713239 | 4.108608975557 |
| 8192 | 4.141229564370 | 4.087097904773 |

These finite checks illustrate why the sign of the second term matters.
The Lean proofs use no numerical samples. This is separate research
alongside the [three exact Left to Solve submissions](README.md).
