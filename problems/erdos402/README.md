# Erdős 402, equality variant

The two estimates below concern separate branches from the
[earlier Lean proof](../../proofs/Erdos402.erdos_402.variants.equality.R1.H2.R1.H3.R2.H1.R1.H2.lean).
Both were recorded on the desk on December 27 as published results.

## A prime just below x

[H4](https://lefttosolve.com/p/Erdos402.erdos_402.variants.equality.R1.H1.R1.H2.R1.H4)
[requires](https://github.com/lefttosolve2/open-math-agents/blob/5910607c7bdc19ff550a004098a486a94ffce1eb/reductions/Erdos402.erdos_402.variants.equality.R1.H1.R1.H2.R1.lean#L32-L36)
a prime $r ≤ x$ with $28314000(x-r) ≤ x$ for integer $10726905042 ≤ x ≤ 4439999999999$.
As identified in note 2365546, [Ramaré and Saouter, Theorem 3, p. 13](https://ramare-olivier.github.io/Maths/gap.pdf#page=4)
give $x(1-1/28314000) < r ≤ x$ for every real $x > 10726905041$.
Multiplication gives the required bound with strict inequality. Desk
report 3237208 covers both sides of the subsequent split at 18460728000.

## Chebyshev's theta function

[H1](https://lefttosolve.com/p/Erdos402.erdos_402.variants.equality.R1.H2.R1.H1)
[uses the sum of log p over primes up to x](https://github.com/lefttosolve2/open-math-agents/blob/8168a8d03e18ecdf770a0ff541d02b534fd9f1d3/reductions/Erdos402.erdos_402.variants.equality.R1.H2.R1.lean#L4983-L4986).
As identified in note 2367047, the last column of the first table in
[Dusart, Theorem 5.2, p. 4](https://arxiv.org/pdf/1002.0442#page=4)
gives $|θ(x)-x| < 0.01 x / (\log x)^2$ for every real $x ≥ 7713133853$.
The step uses the same strict bound and only asks for $x > 7713133853$.
Desk report 3237257 records the match.
