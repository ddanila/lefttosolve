# A350072 — a gap in squarefree supports

[OEIS A350072](https://oeis.org/A350072) asks if the sum of divisors of
n² can divide the square of the prime shift of n for n > 1.
For squarefree n with prime support S, write G(p) = p²+p+1 and let
s(p) be the next prime. Divisibility gives the integer quotient
C = ∏ s(p)² / ∏ G(p).

The research value of [R1.H2.R2](../../reductions/oeis-a350072.R1.H2.R2.lean)
is an unconditional exclusion for every support of size 2 through 16,
regardless of the sizes of its primes or connectivity. The proved H1
also forces a gap in every larger counterexample. R1 already treats
squarefree supports of size one. This does not resolve the infinite case.

## Argument

Let M and u be the largest and second largest primes in S. Write
Q = s(M) and q = s(u). Using [R1](https://github.com/lefttosolve2/open-math-agents/blob/0e291a49eb914a1ddc5607a1f17182d431a767b6/reductions/oeis-a350072.R1.lean)
and Donald Frederick's [quotient argument](https://github.com/lefttosolve2/open-math-agents/pull/262672/files),
each base is 5 modulo 6 and at least 17, and Q divides C.

If M < 4q, then q also divides C. Indeed q cannot divide two different
G-values. For bases a < b, the smaller is below q, and q would divide
either b−a or b+a+1. The first is a positive multiple of six below 4q.
The second is 5 modulo 6 and below 5q. Both are impossible since a
prime q dividing any G-value here is 1 modulo 6. Nor can q² divide
one G-value. The cofactor would be less than 16, yet any nontrivial
cofactor has a prime divisor above 17. G lies strictly between squares.

Telescoping the successor ratios gives 17² C ≤ Q², contradicting
qQ ≤ C since Bertrand gives Q ≤ 2M < 8q. Thus M ≥ 4q.
Telescoping again with M removed yields 17² M² ≤ Q q²,
so Q ≥ 4624.

If S has at most 16 elements, Bertrand gives Q ≤ C ≤ 4¹⁶.
A chain of explicit primes on that interval gives 10s(p) ≤ 13p for
every base p ≥ 17 below Q. Hence C ≤ (13/10)³² < 4624.

H2 still requires excluding strongly connected supports with at least
17 primes and this gap. The next constraint to investigate is how the
prime factors of G(M) fit into the smaller successors' valuation bounds.
