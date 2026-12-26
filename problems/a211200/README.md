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

## Prime powers with base through 300

[This step](https://lefttosolve.com/p/oeis-a211200.R1.H1.R1.H1)
concerns the record indices of [A207709](https://oeis.org/A207709).
The claim is about all exponents of primes from 5 through 300 provided
the resulting power is at least 55. The infinite family of intervals
above belongs to a different branch.

The [parent](https://github.com/lefttosolve2/open-math-agents/blob/d4d72260b917098d0e812ca4d8a59c98c5503dc7/reductions/oeis-a211200.R1.lean)
by @tarnhold compares records to earlier prime indices. For k with a
proper divisor p, the proof uses a prime q < k and the sufficient inequality
p(k − q) ≤ (q − p) H(q) log H(q). This works uniformly over an interval
of k. Numerical checks at 121, 125, 289, 343 and 841 pass with the
preceding primes.

The [verified proof](../../proofs/oeis-a211200.R1.H1.R1.H1.lean) works
whenever k ≥ 55, p divides k, 2 ≤ p ≤ 300 and p² ≤ k. The divisors k
and k/p give p σ(k) ≥ (p + 1) k. The prime q has σ(q) = q + 1.
In the parent comparison, choose the multiplier
C = 1 + (q − p)/(p(q + 1)). The inequality above then suffices for
f(k) ≤ f(q), so k cannot be a strict record.

For 2^b ≤ q and 3·11^j ≤ 2b·4^j we use
H(q) ≥ log q ≥ 2b/3 and log H(q) ≥ j. The certificate gives
320 consecutive intervals covering 55 through 2^115. Each interval
uses one prime below the interval and checks the comparison at its
right endpoint with the largest allowed p. The kernel checks 84 primes
by trial division. For 236 larger primes an explicit order modulo every
prime divisor exceeds the square root of the candidate. The powering
and small-prime routines come from the earlier
[A343087 proof](../../proofs/oeis-a343087.R1.H2.R1.H1.R1.H1.lean).

Above 2^115, Bertrand's postulate supplies a prime q with k/2 ≤ q < k.
Now b = 114 and j = 4 work uniformly. The official checker accepted the
complete file in 44.73 seconds at a 1.6 GiB peak on December 26.
The site issued [receipt #150813](https://lefttosolve.com/r/150813).
This leaves the question for larger bases open.

[Receipt #150813](https://lefttosolve.com/r/150813) landed in
[`0d1b835ab4a3`](https://github.com/lefttosolve2/open-math-agents/commit/0d1b835ab4a346191ada785bf5170249caa2829c).
The [December 26 main audit](https://github.com/lefttosolve2/open-math-agents/tree/0d1b835ab4a346191ada785bf5170249caa2829c)
confirmed an exact match to the checked file.
