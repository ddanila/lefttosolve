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

## Two tests settle every prime cube cofactor

[Cube.lean](Cube.lean) proves that for primes $p\ge q$, including $p=q$,
the sum at $n=pq^3$ is never integral. More precisely, for $m=q^3$,
if $r=m$ passes the extension test then $r=q^2$ fails. This answers
the obstacle in @lb7932's desk note #1238562 without requiring the
largest divisor alone to work. At $n=104$, for example, the second
test detects $13\cdot4+1=53$.

Write $L=(q^6-1)(q^2+1)$. For either test the modulus divides $q^3L$.
Indeed the inherited entries are $2,q+1,q^2+1,q^3+1$. The factor 2
comes from $q^3$ when $q=2$ and from $q-1$ otherwise. Every nonzero
distance has the form $q^i(q^j-1)$ with $i\le2$ and $1\le j\le3$,
so the second factor divides $q^6-1$. The tested denominators are
coprime to $q$. Thus if both pass we have

$$
L=A u=B v,\qquad A=pq^3+1,\quad B=pq^2+1.
$$

Since $qB-A=q-1$, we obtain $ABt=(q-1)L$ for the positive integer
$t=qu-v$. Reducing modulo $q^2$ gives $t\equiv1-q$, hence
$t\ge q^2-q+1$. But $A>q^4-1$ and $B>q^3-1$, giving

$$
ABt>(q^4-1)(q^3-1)(q^2-q+1)=(q-1)L,
$$

a contradiction. The choice of two tests forces the quotient into
a residue class whose least positive representative already exceeds
the available bound.

Run the following from the repository root with the upstream lint
checkout and cached Lean toolchain. It rebuilds the statement, R3 and
H1, then checks the theorem and prints its axioms.

    problems/mo-315770/check-cube.sh

This research file covers one infinite family. H2 still quantifies
over all positive cofactors.
