# Many repetitions among reflected prime sums

Let $p_i$ be the $i$-th prime, starting at $p_1=2$. For a center $n$, put
$S_n(k)=p_{n+k}+p_{n-k}$ for $1\le k<n$.
[OEIS A269043](https://oeis.org/A269043) counts the different integers
attained at least twice. For example, at $n=13$ there are three such
integers, 80, 82 and 84. The last occurs three times, so these give five
unordered pairs of different offsets.

The [square-index ratio project](../a161847/Mean.md) uses the same
prime-rank and Chebyshev estimates to prove a second-order formula for
averages in A161846 and A161847.

## Quantitative results without extra hypotheses

The [Lean project](Asymptotic/ReflectedPrimes.lean) proves both statements below.
The logarithm is natural. Both estimates hold for **every sufficiently large**
integer $n$. The constants and the threshold are existential.

* There is a constant $c>0$ such that at least
  $m=\lfloor\exp(c\sqrt{\log n})\rfloor$ different sums each have at least
  $m$ representations, even if we only use offsets $k\le n/m$.
  See [multiplicity](Asymptotic/ReflectedPrimes/Multiplicity.lean).
  In particular A269043 tends to infinity, as does the analogous count
  with any fixed multiplicity requirement. The same file states the
  eventual collision in the notation of the site.
* There is a constant $c'>0$ such that at least $c'n\sqrt{\log n}$ pairs
  $1\le k<l<n$ satisfy $S_n(k)=S_n(l)$.
  See [pair_growth](Asymptotic/ReflectedPrimes/Dyadic.lean).
  Each pair is counted once. Several pairs may give the same sum.

### Proof

Use $T_n(k)=\vartheta(p_{n+k})+\vartheta(p_{n-k})$, where
$\vartheta(x)=\sum_{p\le x}\log p$. The key exact difference is

$$T_n(k+1)-T_n(k)=\log p_{n+k+1}-\log p_{n-k}.$$

This avoids differentiating any error term in an expansion of the nth
prime. The inputs from the December 31 Tau Ceti release are
[de la Vallée Poussin's estimate for ψ](https://github.com/TauCetiProject/TauCeti/blob/20ae8a5501ee5723520886dcce0052971b6901a7/TauCeti/NumberTheory/Chebyshev/DeLaValleePoussin.lean#L59-L61)
and the [nth prime asymptotic](https://github.com/TauCetiProject/TauCeti/blob/20ae8a5501ee5723520886dcce0052971b6901a7/TauCeti/NumberTheory/NthPrime.lean).
[Mathlib's bound on the prime powers](https://github.com/leanprover-community/mathlib4/blob/3b556f815b813d7d43e156c4ffc2c07abb413ce0/Mathlib/NumberTheory/Chebyshev.lean)
lets us [transfer the error to θ](Asymptotic/ReflectedPrimes/Analytic.lean).

1. For all large $n$, choose any integer $4096\le R\le\exp(b\sqrt{\log n})$
   for a sufficiently small fixed $b>0$. Put $L=\lfloor n/R\rfloor$.
   [Uniform](Asymptotic/ReflectedPrimes/Uniform.lean) proves that $R\le L$,
   $LR\le n\le 2LR$ and $|\vartheta(p_i)-p_i|\le L/R^2$ simultaneously
   for all $n/2\le i\le 2n$.
2. On $L\le k<2L$ the difference above is between $1/(64R)$ and $72/R$.
   To see this, bound the sum of the intervening log primes by the rank
   difference times the extreme logs. Replace θ by the primes with the
   uniform error, then bound the log difference using the two endpoint
   primes. See [Spacing](Asymptotic/ReflectedPrimes/Spacing.lean) and
   [Spread](Asymptotic/ReflectedPrimes/Spread.lean).
3. Thus there are at most $74L/R$ possible integer sums. Two offsets with
   the same sum differ by at most $256L/R$, so each sum has at most
   $257L/R$ offsets. The values with fewer than $r$ representations
   together use at most half the offsets if $148r\le R$. Consequently
   at least $R/514$ values have at least $r$ representations.
   [Counting](Asymptotic/ReflectedPrimes/Counting.lean) proves this with
   integer inequalities. Take $c=b/2$, $r=m$ and $R=514m$.
4. For the pair estimate, Cauchy–Schwarz bounds the sum of the squares
   of the multiplicities from below by $LR/74$. After removing the
   diagonal and identifying swapped pairs, [Pairs](Asymptotic/ReflectedPrimes/Pairs.lean)
   gives at least $n/308$ pairs in one band. Starting at 4096 and
   doubling $R$ gives disjoint bands. There are at least a constant
   times $\sqrt{\log n}$ of them.

[Earlier work by Falcury](https://github.com/Falcury/open-math-agents/blob/26c4d30c9dd7e60e819f4f43d93192bbfbfeb453/research/ReflectedPrimeMultiplicity.lean#L191-L243)
obtained arbitrarily many values with any fixed multiplicity, localized
near a smooth main term, assuming an expansion of the nth prime.
Here the scale, the restriction on the offsets and the pair count are
quantitative. The analytic input is proved in the imported Lean libraries.

### Replay the quantitative results

Use the self-contained Lake project with Lean 4.38.0-rc2. The manifest
pins Tau Ceti at `20ae8a5501ee` and Mathlib at `3b556f815b81`.
From this repository root, with elan installed, run the following.
The cache steps make use of published dependency builds.

```sh
cd problems/a269043/Asymptotic
export LEAN_NUM_THREADS=2
CAP_GB=16 ../../../scripts/capped.sh timeout 1800 lake exe cache get
lake cache get --package=TauCeti --mappings-only
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
CAP_GB=16 ../../../scripts/capped.sh timeout 1800 lake build \
  TauCeti.NumberTheory.Chebyshev.DeLaValleePoussin \
  TauCeti.NumberTheory.NthPrime TauCeti.NumberTheory.PrimeCounting
../../../scripts/capped.sh timeout 1800 lake build ReflectedPrimes
```

On January 2, 2027 the clean project build after dependency preparation
took 82.42 s with a 7 GiB limit and peak process RSS 5,771,868 KiB.
All 11 local modules compiled without warnings. The four final axiom
reports contain only `propext`, `Classical.choice` and `Quot.sound`.
During setup the first `lake exe cache get` under 7 GiB stopped on
signal 9 after 43.34 s (peak process RSS 1,246,416 KiB, downloads on
tmpfs). Resuming that dependency step under 16 GiB worked. Cache
storage also had to be split across two temporary filesystems.

## Every n greater than 3, using the published inequalities

There was already a mathematical argument for this range.
See [the parent discussion](https://lefttosolve.com/api/desk/board?problem=oeis-a269043)
including DavidS416's note 636526 and sturdy4days's note 2332855.
[The reduction](https://github.com/lefttosolve2/open-math-agents/blob/fa218cc2a7a0fc3800750fc9267ebbe76f1806b0/reductions/oeis-a269043.R1.H2.R1.lean#L226-L252)
by para1lel combines three ingredients.

* [para1lel's proof](https://github.com/lefttosolve2/open-math-agents/pull/194489)
  covers $4\le n\le 5000$.
* [sturdy4days's proof](https://github.com/lefttosolve2/open-math-agents/pull/248077)
  covers $5001\le n<10^6$ with $l\le51$.
* For $n\ge10^6$, apply [Dusart, Propositions 6.7 and 6.6, p. 8](https://arxiv.org/pdf/1002.0442#page=8)
  to the ranks near $n$. The correction in the lower bound is
  $(\log\log m-2.1)/\log m$ from $m=3$ onward. The upper bound
  uses $2$ in place of $2.1$ from $m=688383$ inclusive.

[Comparison.lean](Comparison.lean) checks that the two printed inequalities
give the actual formal hypotheses, down to the inclusive endpoints.
[Assembly.lean](Assembly.lean) applies both finite proofs and the
reductions. Its conclusion for **all** $n>3$ still takes Dusart's two
inequalities as explicit premises. The eventual theorem above needs
neither premise and supplies no explicit threshold for closing this gap.

The [lower](https://lefttosolve.com/p/oeis-a269043.R1.H2.R1.H2)
and [upper](https://lefttosolve.com/p/oeis-a269043.R1.H2.R1.H3)
steps had respectively zero and one prior recorded attempts and no
active teammates. On January 2, both citations were recorded in the
[public register](https://lefttosolve.com/api/solved-elsewhere)
and on the two boards, notes 3457272 and 3457289. These are reports
of prior results. No first-solve credit or site proof submission is
claimed for either bound or for the asymptotic companion.

### Replay the comparison and numerical checks

From the repository root in the Lean and Mathlib 4.33.1 environment,
run the following. The numerical check needs Python, NumPy and curl.

```sh
lake env python3 problems/a269043/check.py
scripts/capped.sh timeout 1800 python3 problems/a269043/audit.py
```

The first command checks the Git object IDs of five pinned upstream
files. For offline use pass `--source DIR` with that checkout.
The script converts the open statement into a proposition, updates
its type reference and renames the two colliding proof declarations.
No finite proof body changes. A clean replay checked seven modules and
six axiom reports, each containing only the three standard axioms above.

The independent sieve matches all 1,000 terms of
[Michel Lagneau's table](https://oeis.org/A269043/b269043.txt).
For $4\le n<10^6$ the largest first repeated offset is 51, attained
only at $n=590375$. At larger sample indices the two counts differ
substantially. These computations play no role in the asymptotic proofs.

| $n$ | Distinct repeated sums | Pairs $k<l$ | Maximum multiplicity |
| ---: | ---: | ---: | ---: |
| 13 | 3 | 5 | 3 |
| 100 | 26 | 108 | 6 |
| 1,000 | 217 | 1,898 | 20 |
| 10,000 | 2,045 | 22,503 | 34 |
| 100,000 | 20,034 | 267,292 | 45 |
| 1,000,000 | 195,932 | 3,811,864 | 166 |
