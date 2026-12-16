# A211200 short prime intervals

The [upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/4651e135645a3d1c35b01eb0e33b299d218f52c6/reductions/oeis-a211200.R1.H2.R1.lean)
asks in H2 for a prime in each interval

$$[x,x+(m/2)\sqrt{x}\log x],\qquad x=\exp(\exp(m/e^\gamma)-\gamma),\quad m\ge7.$$

Here $\gamma$ is Euler's constant. [witnesses.json](witnesses.json)
covers every integer level from 7 to 15. The last prime has 1974 digits.
These primes witness interval membership only. The first prime at each
level and the record indices of [A211200](https://oeis.org/A211200)
are separate questions.

## Verification

Each row gives m, a, k, w. Set $F=2^a$ and $p=kF+1$.
[windows.py](windows.py) compares p with both endpoints using Arb
interval arithmetic at 9000 bits. It requires strict inequalities.
The integer endpoints rounded inward also agreed in a separate
11000-bit MPFR calculation.

The checker verifies $F^2>p$ and $w^{(p-1)/2}\equiv-1\pmod p$ by
exact integer arithmetic. For any prime divisor q of p, q is odd and
the order of w modulo q divides p−1 but does not divide (p−1)/2.
Consequently F divides this order and hence q−1. Every prime divisor
exceeds the square root of p, proving primality.

From the repository root, with python-flint 0.9.0 installed, run

```sh
scripts/capped.sh python3 problems/a211200/windows.py
```

To reconstruct the witnesses, install gmpy2 2.3.2 and append
`--find`. The search chooses the smallest power of two whose square
exceeds the integer upper endpoint. It scans candidates 1 modulo F
and uses a probable prime filter only to accelerate discovery.

These are external computational certificates. The Lean target still
requires all larger m. The window contains roughly $m\log(x)$
candidates up to constant factors on this grid, with no guarantee
that any of them is prime. [PR #300544](https://github.com/lefttosolve2/open-math-agents/pull/300544)
also proposes a reduction of the same step.
