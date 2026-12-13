# Sun's shifted divisor sum

[MO 315770](https://mathoverflow.net/questions/315770) asks whether the sum of
1/(d+1) over divisors of a positive integer n is ever integral. The root is open.

## A finite list for each cofactor

Write n = pm with p the largest prime divisor. For each r dividing m let
L(m,r) be the lcm of all s+1 with s dividing m and all |r−s| with s
dividing m and s ≠ r. If the sum is integral, **pr+1 divides L(m,r) for
every r dividing m**. In particular enumerate divisors u of L(m,m) and
keep only primes p = (u−1)/m. This finite list depends solely on m.

The [reduction](../../reductions/mo-315770.R3.lean) clears every denominator
except pr+1. Divisors of pm come from s or ps with s dividing m, even
when p divides m. The [H1 proof](../../proofs/mo-315770.R3.H1.lean) uses
r(ps+1)−s(pr+1) = r−s to replace competing ps+1 entries by distances
for every prime power dividing pr+1. The inherited entries stay in the
lcm. This gives a reusable bound for every m, independent of H2.
Credit to @lb7932's R1.H2.R1 and ArneBewersdorff's desk work for the
prime power and denominator arguments.

## Remaining question

H2 asks whether some proper divisor r always eliminates each surviving p.
This would suffice for the conjecture. A survivor would only refute H2.
For example 104 = 13 × 8 passes because 105 divides 1260, but at r = 2
the required 27 fails to divide 90.

Run `scripts/capped.sh python3 problems/mo-315770/sieve.py` from the repository
root. Of 199,999 integers from 2 through 200,000, 436 passed at r = m
and zero passed all tests. This experiment leaves unbounded m open.

## Filing

Both files passed stock lint and kernel checks against the statement at
91d475fe9d. [Receipt 92540](https://lefttosolve.com/api/submissions/0de5008d77dafb59e62ec7fc)
covers R3. Recheck the parent and competition before filing H1.
