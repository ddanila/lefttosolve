# A276493 · Trial factors of the companion integer

[OEIS conjecture (1)](https://oeis.org/A276493) requires three primes for
$x=2^{127}-1$. The [statement](https://github.com/lefttosolve2/open-math-agents/blob/0564b0fbcc6a751df5456c60f9007dc6c2063112/statements/oeis-a276493.lean)
asks about $x$, $2^x-1$ and

$$N = 2^x + 2x - 3 = 2^x + 2^{128} - 5.$$

A proper factor of any one would refute the claim. The
[distributed double Mersenne search](https://www.doublemersennes.org/download.php)
already targets the second integer, MM127. This scan concerns only $N$.
On the [desk](https://lefttosolve.com/p/oeis-a276493), @qitanda reported
no factor of $N$ below $2^{35}$ in note 909355.

## Method

[scan.cpp](scan.cpp) sieves odd candidates in segments. Every odd composite
below $2^{40}$ has a prime divisor below $2^{20}$, and the marking starts
at the larger of the first multiple in the segment and the prime's square,
adjusted to an odd multiple. For each surviving prime $p$, Fermat's little
theorem reduces the exponent to $x\bmod(p-1)$. The program squares and
conditionally doubles four independent residues in parallel.

For $R=2^{64}$, Montgomery reduction adds $mp$ to $z$ with
$m=-zp^{-1}\bmod R$, then shifts right by 64. The inverse seed
$(3p)\mathbin{\mathrm{xor}}2$ works modulo 32 for odd $p$. Four Newton
updates double the number of correct bits each time, so unsigned 64-bit
arithmetic suffices. For $z<pR$ the result lies below $2p$ and the
128-bit sum cannot overflow since $p<2^{40}$. After doubling, the next
square is below $16p^2<pR$. The final addition uses $2(x\bmod p)$,
and adding $p$ before subtracting 3 avoids unsigned underflow.

The independent calculation starts at 1 and applies $v\gets 2v^2\bmod p$
127 times, yielding $2^{2^{127}-1}\bmod p$. It uses ordinary division
and the full exponent. The program compares both calculations for every
prime in the scan below $2^{22}$, primes congruent to 1 modulo 16384,
and every candidate factor. The counts are checked separately against
[the prime counts at powers of two](https://oeis.org/A007053/b007053.txt).

## Reproduction

From the repository root, run the following. The two arguments give
the exponents of the inclusive lower and exclusive upper bounds.
The scan prints each factor immediately. An interval is complete only
once its prime count is printed and the process exits successfully.

```sh
scripts/capped.sh g++ -std=c++17 -Wall -Wextra -O3 -march=native -fopenmp \
  problems/a276493/scan.cpp -o .oma/scan276493
scripts/capped.sh timeout 1800 .oma/scan276493 2 38
```

## Result on 2026-12-12

All 36 interval counts matched. No factor or comparison failure appeared.
The three runs used this same executable with endpoints 2, 23, 35 and 38.

| Prime interval | Primes tested |
| --- | ---: |
| $[2^2,2^{23})$ | 564,161 |
| $[2^{23},2^{35})$ | 1,479,642,116 |
| $[2^{35},2^{36})$ | 1,394,192,236 |
| $[2^{36},2^{37})$ | 2,712,103,833 |
| $[2^{37},2^{38})$ | 5,279,763,824 |

The two smaller primes are immediate. $N$ is odd, and modulo 3 we
have $2^x\equiv 2$ and $2^{128}\equiv 1$, so $N\equiv 1$.
This independently reproduces the previous range and rules out factors
below 274,877,906,944 by computation. The companion's primality remains
open. A factor above this bound could still lead to a short Lean disproof
by modular exponentiation without evaluating $2^x$.
