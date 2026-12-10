# Additional congruences for the prime quadruples in MO 214595

The platform's reduction excludes 2,090 of the 2,520 classes \(r\equiv3\bmod 6\) in a period of 15,120. An expanded cover using 27 additional congruences leaves 39,051 classes out of the 47,300 lifted survivors in a period of 1,663,200. This eliminates another 8,249 classes, about 17.4% of the lifted survivors. [Original question](https://mathoverflow.net/questions/214595/between-fermats-primes-and-the-twin-primes) · [Pinned reduction](https://github.com/lefttosolve2/open-math-agents/blob/a4e0dbf7e55f94fb328a79f9f6263d1c1ff13182/reductions/mo-214595.R1.H2.R1.lean)

For each prime \(q\le10^8\), the search iterated \(x_{r+1}=x_r^2\bmod q\) starting from \(x_0=10\bmod q\) and considered cycles whose period divides 1,663,200. Once \(r\ge v_2(q-1)\), the order of \(x_r\) is odd, so squaring permutes its cyclic subgroup. Checking one cycle return then certifies a divisor for every exponent in the corresponding residue class. All recorded divisors are proper for \(r\ge512\), since they are at most \(10^8\) and every candidate number exceeds that bound.

The verifier checks each prime, its hit and cycle return, and the survivor count. Run it from the repository root with `scripts/capped.sh python3 problems/mo-214595/check_periodic_divisors.py`. The surviving classes still need to be handled to prove finiteness.

## Which divisors can recur

For an odd prime q coprime to 10, write the multiplicative order
of 10 modulo q as 2^s t with t odd. At exponent r, the order of
10^(2^r) is exactly 2^max(s-r,0) t. Before r=s these orders are
all different and even, so a specified value −k can occur at
most once in this initial segment and can never recur in the
odd-order cycle. Such a divisor satisfies q >= 2^(r+1)+1 since
2^(r+1) divides its order bound q−1. For r>=s the period is
the multiplicative order of 2 modulo t, with period 1 for t=1.
Each offset that occurs gives exactly one residue per prime
in that period.

In particular, every prime divisor of 10^(2^r)+1 has order
2^(r+1) for the base 10, so offset 1 contributes no recurring
divisor class. For offset 9 a recurring divisor must have
q≡1 mod 4: a residue of odd order is a square and −9 is a
square modulo q only when −1 is a square (q=3 cannot divide
the expression). Thus a finite-period approach to the
remaining classes can use only offsets 3, 7 and 9. These
order restrictions leave the finiteness claim open.
