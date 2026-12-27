# Last reversals in three prime counts

For each positive integer k, compare the number of primes in two
adjacent intervals of length k. Call it a reversal if the right
interval has strictly more primes. The following table gives **all**
reversal counts and the last occurrence in each sequence. The last
two columns are the prime counts at that occurrence.

| Sequence | First interval | Reversals | Last k | Left | Right |
|---|---|---:|---:|---:|---:|
| [A342070](https://oeis.org/A342070) | (k, 2k] | 32 | 1323 | 166 | 167 |
| [A342071](https://oeis.org/A342071) | (2k, 3k] | 194 | 3977 | 424 | 425 |
| [A342839](https://oeis.org/A342839) | (3k, 4k] | 876 | 11895 | 1109 | 1111 |

The proof uses an unconditional published estimate and a finite sieve.
[The Lean file](AdjacentPrimeCounts.lean) checks the analytic implication
and the reduction to this finite test. It takes the published estimate
as a hypothesis. The sieve runs separately in Python. These two dependencies
remain to be combined in a full Lean proof for site submission.

## Why the comparisons stop

In fact let k ≥ 4,000,000 and let x be **any** integer with k ≤ x ≤ 3k.
Then

$$
\pi(x+k)-\pi(x) \ge \pi(x+2k)-\pi(x+k).
$$

Write $E(t)=\vartheta(t)-t$, where $\vartheta(t)=\sum_{p\le t}\log p$
over primes. All logarithms are natural. Pierre Dusart, [*Estimates of
Some Functions Over Primes without R.H.*, Theorem 5.2, page 4](https://arxiv.org/pdf/1002.0442#page=4),
gives $|E(t)|<0.2t/\log^2t$ for $t>3{,}594{,}641$. This applies everywhere
in the two intervals, including their endpoints.

Set $L=\log x$. Choose $C$ so that $0.2\le CL$. Then
$|E(t)|\le Ct/\log t$ for every $t\ge x$. By partial summation,
on either interval $(a,b]$ the error in using the logarithmic integral is

$$
\pi(b)-\pi(a)-\int_a^b\frac{dt}{\log t}
=\frac{E(b)}{\log b}-\frac{E(a)}{\log a}
+\int_a^b\frac{E(t)}{t\log^2t}\,dt .
$$

Thus the sum of the two absolute errors is at most

$$
\frac{C(4x+4k)}{L^2}+\frac{2Ck}{L^3}.
$$

Now bound $\log(x+2k)$ by $rL$. For $x\le t\le x+k$ we have
$t\le4k$, so $(t+k)/t\ge5/4$. The first integral exceeds the
second by

$$
\int_x^{x+k}\frac{\log((t+k)/t)}{\log t\log(t+k)}\,dt
\ \ge\ \frac{0.22 k}{(rL)^2},
$$

using $\log(5/4)>0.22$. To compare these bounds, take the following
constants. Here $4x+4k\le m k$ and $L\ge L_0$.

| Range | $L_0$ | $C$ | $m$ | $r$ | Upper bound on $C(m+2/L_0)r^2$ |
|---|---:|---:|---:|---:|---:|
| $2x\le5k$ | 15 | 1/75 | 14 | 1.074 | 0.218 |
| $2x>5k$ | 16 | 1/80 | 16 | 1.037 | 0.217 |

For the first line $x\ge4{,}000{,}000$ and $x+2k\le 3x$.
For the second $x>10{,}000{,}000$ and $x+2k<9x/5$.
The inequalities $\log 3<1.10$ and $\log(9/5)<0.59$
give the stated values of $r$. Both final entries are less than
0.22, so the main term exceeds the possible error.

## How to verify the finite part

Run `scripts/capped.sh python3 problems/a342071/count.py` from the
repository root. The [sieve](count.py) marks every composite through
20,000,000 by crossing out multiples of each prime p starting at p².
Every composite in the range has a prime divisor at most the square
root of the limit. Prefix sums give π including the upper endpoint.
The script checks every integer from 1 through 3,999,999 for all
three rows and compares the results with the table.

As independent points of comparison, upstream has Lean certificates
for [A342070 through 758710](https://github.com/lefttosolve2/open-math-agents/blob/b9e5d9997deed9d0eb877fe4e3b88cbecda4337b/proofs/oeis-a342070.R2.H2.lean),
[A342071 through 499999](https://github.com/lefttosolve2/open-math-agents/blob/b9e5d9997deed9d0eb877fe4e3b88cbecda4337b/proofs/oeis-a342071.R1.H3.lean)
and [A342839 through 3999999](https://github.com/lefttosolve2/open-math-agents/blob/b9e5d9997deed9d0eb877fe4e3b88cbecda4337b/proofs/oeis-a342839.R2.H2.lean).
The last includes the exact count of 876.

## A counterexample to a different lower bound

The [first premise of A342071 R1](https://github.com/lefttosolve2/open-math-agents/blob/93953e950f0abf98eac22f9646ada58d8db51c5e/reductions/oeis-a342071.R1.lean#L15-L19)
asks for a lower bound on π(n) for every n > 88783. As @7fff-zip
observed in [desk note 820906](https://lefttosolve.com/p/oeis-a342071.R1.H1),
it already fails at n = 88784. The [finite check](count.py) verifies this
using integer counts and rational arithmetic.

Take q = 5697/500. The sum of qⁱ/i! from i = 0 through 29 exceeds 88787.
The remaining terms are positive, so exp(q) > 88784 and 0 < log(88784) < q.
The sieve gives π(88784) = 8596. Substituting q for the logarithm
decreases the proposed lower bound, yet even then

    88784 · (1/q + 1/q² + 2/q³) − 8596 = 18090795692/184900743873 > 0.

The [finite version of this bound in A342839](https://lefttosolve.com/p/oeis-a342839.R1.H1.R1.H1)
also includes 88784 and has the same issue after division by log³(n).
The three-interval argument above uses Dusart's Theorem 5.2 on θ
starting at four million. It never uses this lower bound on π.

## Formal verification and credit

[AdjacentPrimeCounts.lean](AdjacentPrimeCounts.lean) imports Mathlib
and was checked with Lean 4.33.1. In a matching Mathlib environment,
run `lean problems/a342071/AdjacentPrimeCounts.lean` through
`scripts/capped.sh`. The theorem `classification` identifies the entire
reversal set with the finite filter under `ThetaEstimate`. Its axiom
audit reports only `propext`, `Classical.choice` and `Quot.sound`.

The partial summation proof adapts [@brownjasonlee's A342070
reduction](https://github.com/lefttosolve2/open-math-agents/blob/b9e5d9997deed9d0eb877fe4e3b88cbecda4337b/reductions/oeis-a342070.R2.lean).
[The earlier argument](../a342070/README.md) uses Schoenfeld's estimate.
For A342839, @HBreitkreutz's [desk note 153185](https://lefttosolve.com/p/oeis-a342839)
already uses Dusart with a cutoff of ten million. The comparison above
uses a common cutoff of four million, where the existing A342839
finite proof ends.
