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

## Stronger minimum-prime bound

[SupportFloor.lean](SupportFloor.lean) is a separate local theorem. It
strengthens the lower bound on every member of S from 17 to 839.
It does not change the file submitted under receipt #101885.

Every prime divisor r of G(p) must be s(u) for some u in S. Since u
is prime, it is uniquely the prime immediately before r. For example,
17 forces 293 via r = 307. Then 293 forces 86137 via r = 86143.
But 86137 is 1 modulo 6, contradicting R1's squarefree residue lemma.
The certificate checks 86 exclusions, including intermediate primes,
then exhausts the possible residues below 839. It does not assert that
839 itself is feasible. In fact the next chain from 839 encounters the
much larger factor 496669038757, beyond the generator's million cutoff.

[LargeSuccessor.lean](LargeSuccessor.lean) proves Q ≥ 16 · 839² = 11,262,736
for every support satisfying the divisibility with at least two primes.
It applies the telescoping inequality with lower bound 839 after removing M.
The quotient bound from R1.H2.R2 then gives 839² (M²+M+1) Q ≤ Q² q².
Use 4q ≤ M and cancel Q q² to obtain the result.

To reproduce with the same Lean environment, compile the submitted R2 as
`OMAReductions.R_oeis_a350072_R1_H2_R2` alongside R1. Compile
`SupportFloor.lean` as `SupportFloor.olean` in the module search path.
Then run `scripts/capped.sh lean -j1 -DautoImplicit=false problems/a350072/LargeSuccessor.lean`.
The axiom report for `SupportFloor.largeSuccessor` lists only propext,
Classical.choice and Quot.sound.
The remaining obstacle is controlling arbitrarily large prime supports.

Checked with Lean 4.33.1 against statement blob `72908c06b421` and R1
blob `f522cd34808c`. With their modules in LEAN_PATH run
`scripts/capped.sh lean -j1 -DautoImplicit=false problems/a350072/SupportFloor.lean`.
The axiom report lists propext, Classical.choice and Quot.sound.
Two exploratory runs of `bash .oma/pass332/lean .oma/pass332/min.lean`
hit the 7 GiB cap at 14:52:12 and 14:53:05 UTC on December 16.
The checked version separates the prime gaps and forced exclusions
into lemmas and enumerates only the residue class 5 modulo 6.
