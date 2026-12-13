# A203527 and the cost of deleting primes

[OEIS A203527](https://oeis.org/A203527) asks whether the product of
pair sums of the first $n$ positive nonprimes is divisible by the
superfactorial through $n-1$. The [prime deletion argument](https://github.com/lefttosolve2/open-math-agents/blob/ab5596fe49347485b8a9cb033c851d8aa375ba4e/reductions/oeis-a203527.R1.H1.R1.lean)
by @wesleyfei1 motivates the following test of a stronger claim.

Take an odd prime $p$, $M=kp$ with $2M<p^2$, and delete a subset of
the primes through $M$ containing $p$. Let $D$ count the deletions,
$n=M-D$, $m=\lceil D/p\rceil$, and $G$ count unordered pairs of
distinct deleted primes whose sum is divisible by $p$.

The full interval has $k$ entries per residue. Hence it has
$pk^2-k$ ordered pairs of distinct entries summing to zero modulo $p$.
Deleting both rows and columns for the primes removes $2(kD-1)$
incidences before correcting the double count of $2G$. No pair sum
contains two factors of $p$. Meanwhile the required valuation is
$\sum_{j=0}^{n-1}\lfloor j/p\rfloor$, with $\lfloor n/p\rfloor=k-m$.
The exact surplus $S$ satisfies

$$2S=2G-2mD+pm(m-1)+(p-1)k+2.$$

For $p=2017$ and $k=1008$, delete only primes whose residues lie
between 0 and 1008 inclusive. This retains all nonprimes and forces
$G=0$. The stronger divisibility claim fails.

| Primes deleted | D | G | Actual valuation | Required | Surplus |
| --- | ---: | ---: | ---: | ---: | ---: |
| Selected residues | 75,586 | 0 | 948,509,353 | 948,947,605 | −438,252 |
| All | 151,242 | 5,669,326 | 877,917,431 | 876,978,015 | 939,416 |

The same obstruction occurs for arbitrarily large odd primes. Set
$k=(p-1)/2$ and delete $p$ together with the more populated half of
the two residue intervals $[1,k]$ and $[k+1,p-1]$. Then $G=0$ and
$D\ge\pi(M)/2$. The elementary lower bound from the central binomial
coefficient suffices. Since $M$ is even, each prime power contribution
to $\binom{M}{M/2}$ is at most $M$ by the factorial valuation formula,
so $M^{\pi(M)}\ge 2^M/(M+1)$. Thus $D^2/p$ eventually exceeds $M$.
But twice the required valuation is at least $n^2/p-n$, and the
ordered count above then gives $2S\le n-k+2-D^2/p<0$.

Run `scripts/capped.sh python3 problems/a203527/deletion.py` to compare
direct pair counts with the formula. This rules out a proof valid for
every subset of deleted primes. The actual sequence still requires
control of the opposite-residue counts.
