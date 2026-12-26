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
