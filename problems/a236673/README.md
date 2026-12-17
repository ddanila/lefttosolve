# A236673 and decimal windows

The [OEIS conjecture](https://oeis.org/A236673) asks for every exponent
from 107 onward. [Upstream H1](https://github.com/lefttosolve2/open-math-agents/blob/e27871aeca482641340faad53f5e9351e5daff9e/proofs/oeis-a236673.R1.H1.lean)
covers the initial count and exponents through 10000. H2 asks for the entire tail.

Run `scripts/capped.sh python3 problems/a236673/check.py` from the project root.
The check finds 43 hits below 107, the last at 105. For 107 through 1000000
the shortest suffix containing every digit has maximum length 158, first
attained at exponent 891881. The script keeps the residue modulo 10^158
and pads it only when the power has overflowed the block. For k ≥ 500
this follows from 3^5 > 100. This is numerical evidence outside Lean.

## A bound for the number of exceptions

For m ≥ 4 the order of 3 modulo 10^m is P = 10^m / 20.
Indeed, modulo 5 the order is 4. For a positive multiple d of 4,
lifting the exponent gives v₅(3^d − 1) = 1 + v₅(d) and
v₂(3^d − 1) = 2 + v₂(d). Thus both valuations reach m exactly
when d is divisible by 2^(m−2) 5^(m−1).

Take X ≥ 500 and the least m ≥ 4 with P ≥ X. Then 10^m ≤ 200 X.
The exponents 0 ≤ k < X have pairwise distinct residues of 3^k modulo
10^m. At most 3m exponents have fewer than m digits since 3³ > 10.
For all others the padded suffix consists of real digits. For each
missing digit there are only 9^m possible suffixes. Hence at most

    3m + 10 · 9^m = O(X^(log₁₀ 9))

exponents below X can fail. This gives density one, allowing infinitely
many exceptions.

## Why inspecting both ends cannot finish H2

Fix any width m ≥ 4 and any lower bound B. Choose a multiple D of P
greater than B and large enough that 3^D has more than 2m digits.
Consider fractional parts of jD log₁₀ 3 for j from 0 to 10^(m+2).
Two lie in one of 10^(m+2) equal subintervals. Subtract their indices
in increasing order and multiply by D to get k ≥ D. Then 3^k ends
in m−1 zeroes followed by 1. Also k log₁₀ 3 lies within 10^(−m−2)
of an integer. Since |10^t − 1| ≤ 3|t| for |t| ≤ 0.01, the first m
digits are either 1 followed by zeroes or all nines. Neither end
contains 2. Thus even a combined prefix and suffix test of arbitrary
fixed width must miss a digit for arbitrarily large exponents.
A uniform proof needs control over the intervening digits on these inputs.
