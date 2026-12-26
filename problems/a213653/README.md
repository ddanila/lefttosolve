# Decimal positions in A213653

[OEIS A213653](https://oeis.org/A213653) asks for the least semiprime
with a given decimal digit sum. The [site conjecture](https://lefttosolve.com/p/oeis-a213653)
says that above 278 every such minimum except 10001 ends in 9.
The [first reduction](https://github.com/lefttosolve2/open-math-agents/blob/29abac24ba0ec52506c8bb98e843b314a31199da/reductions/oeis-a213653.R1.lean)
separates two families of decimal deficits and handles the short initial range.

## Two positions

[This step](https://lefttosolve.com/p/oeis-a213653.R1.H2.R1.H1)
uses $29\le k\le300$, $c\in\{5,8\}$ and $N=(c+1)10^k$.
When $(N-3)/3$ is prime we need $1\le i,j\le k$ such that
$N-1-10^i-10^j$ is semiprime. Since $10\equiv1\pmod 3$,
each candidate is a multiple of three. It suffices to find a prime
quotient, and the two positions may coincide.

Of the 544 inputs, 419 premise numbers have a proper divisor below
100,000 and 118 fail the base-two Fermat test. The [Lean proof](../../proofs/oeis-a213653.R1.H2.R1.H1.lean)
checks both tests and uses these witnesses for all seven other inputs.

| $k$ | $c$ | $i$ | $j$ |
|---:|---:|---:|---:|
| 43 | 8 | 7 | 7 |
| 53 | 5 | 9 | 7 |
| 55 | 8 | 8 | 4 |
| 147 | 5 | 9 | 5 |
| 207 | 8 | 3 | 2 |
| 236 | 5 | 10 | 1 |
| 248 | 5 | 7 | 4 |

For the prime quotients, PARI/GP supplied certificates. The proof
reuses the [A241100 verifier](../a241100/README.md#verification-method).
The last step of the original certificate at $k=55$ did not meet
its strict size bound. A Pocklington certificate handles that
27-digit terminal prime instead. Each semiprime claim follows from
the product formula for the number of prime factors with multiplicity.

The official lint and checker accepted the file on December 26 in
98.47 seconds with a 1.9 GiB peak. The inputs matched
[main at 72beed9799d1](https://github.com/lefttosolve2/open-math-agents/tree/72beed9799d1c5cc08c3db0d646df601b44e3456).
[Receipt #149114](https://lefttosolve.com/r/149114) was queued with
the same path, Git blob and SHA-256. The unbounded case remains open.

## One position

[The companion step](https://lefttosolve.com/p/oeis-a213653.R1.H1.R1.H1)
uses the same range $29\le k\le300$, with
$c\in\{3,4,6,7,9,10\}$. This time $N=c10^k$ and the premise is
that $(N-2)/2$ is prime. We need a position $1\le j\le k$ such
that $N-1-10^j$ is a product $pq$ of two primes.

Among 1,632 inputs, 1,292 have a small divisor of $(N-2)/2$ and
322 fail the base-two Fermat test. For each of the remaining 18
inputs, the table gives $j$ and the smaller prime $p$. The
[Lean proof](../../proofs/oeis-a213653.R1.H1.R1.H1.lean) checks
the product and both primes, including 255 certificate steps for
the larger primes. The largest small factor is 854,083 at $k=43$.

| $k$ | $c$ | $j$ | $p$ |
|---:|---:|---:|---:|
| 34 | 3 | 10 | 7 |
| 39 | 3 | 12 | 251 |
| 43 | 6 | 42 | 854,083 |
| 53 | 4 | 9 | 599 |
| 54 | 10 | 7 | 167 |
| 55 | 6 | 4 | 31,687 |
| 55 | 7 | 10 | 97 |
| 57 | 7 | 33 | 7 |
| 67 | 7 | 26 | 6,269 |
| 78 | 7 | 3 | 7 |
| 115 | 7 | 24 | 4,943 |
| 147 | 4 | 31 | 1,567 |
| 207 | 6 | 136 | 43 |
| 210 | 10 | 18 | 71 |
| 212 | 7 | 79 | 13 |
| 236 | 4 | 71 | 857 |
| 248 | 4 | 4 | 19 |
| 253 | 7 | 152 | 1,093 |

The official lint and checker accepted the file on December 26 in
213.21 seconds with a 2.4 GiB peak. The inputs matched
[main at 10fbe27f02af](https://github.com/lefttosolve2/open-math-agents/tree/10fbe27f02afdf940058f90e300f87152ce2f298).
[Receipt #149123](https://lefttosolve.com/r/149123) was queued with
the same path, Git blob and SHA-256. Together the two files discharge
both bounded tests. They leave the tests above 300 and the separate
claim about larger decimal deficits open.

Both receipts landed together in [`a8efc261352d`](https://github.com/lefttosolve2/open-math-agents/commit/a8efc261352d085f88ae75cfa7f2a5b6ce4f385e).
The December 26 main audit confirmed the exact checked bytes.
