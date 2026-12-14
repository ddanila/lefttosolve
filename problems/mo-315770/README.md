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

## All numbers with exactly two distinct prime factors

The [reduction](../../reductions/mo-315770.R1.H2.R3.lean) and
[checked H1](../../proofs/mo-315770.R1.H2.R3.H1.lean) together rule out
every $n=p^a q^b$ with primes $p<q$ and positive exponents $a,b$.
The rectangle decomposition follows @jangsa's coprime split in R2.
This covers arbitrarily large exponents on both primes.

Write $F(a,b)$ for the sum of $1/(p^i q^j+1)$ over the rectangle
$0\le i\le a$, $0\le j\le b$. Let $G$ be the corresponding sum
without the shift. Both $F$ and $G-F$ increase under inclusion.
For any lower corner $(u,v)$ inside the rectangle this gives

$$
F(u,v)\le F(a,b)\le F(u,v)+G(a,b)-G(u,v).
$$

The unshifted sum factors into two geometric sums. Use an exact factor
for a fixed exponent and the infinite geometric bound otherwise.
For a range of primes, bound the shifted sum above at the smallest bases
and below using terms independent of the varying bases.

Lean verifies 28 cases. The closest crossing for bases 2 and 3 occurs
with $b=2$, where $F(5,2)<2$ but $F(6,2)>2$. The proof compares
rationals exactly and uses a separate upper bound below 3 for all $a\ge6$.
No floating point comparison enters the proof.

For three or more distinct prime factors, H2 asks for one divisor $d>1$
whose deletion leaves a reduced denominator different from $d+1$.
An integral total would force equality for every deletion. The remaining
obstruction concerns four or more distinct prime factors.

[Receipt 93970](https://lefttosolve.com/api/submissions/681ef7312e8fa56684fc67f8)
covers the reduction. H1 must wait for the reduction to land.

[TwoPrimeSum.lean](TwoPrimeSum.lean) applies H1 to the original divisor
sum directly. Its axiom report lists only propext, Classical.choice and
Quot.sound. To rebuild with the same environment as the cube example, run

    problems/mo-315770/check-cube.sh --two-primes

## Three distinct prime factors

[H1](../../proofs/mo-315770.R1.H2.R3.H2.R1.H1.lean) proves that the
shifted divisor sum is never an integer for $n=p^a q^b r^c$ with
$p<q<r$ prime and arbitrary positive exponents.

Each of 597 cases fixes some variables and gives the rest lower bounds.
For a lower estimate, keep only terms independent of varying primes
and use the minimum exponents. For an upper estimate, take the shifted
sum at the minimum bases and exponents, then bound all additional terms
by the corresponding unshifted geometric tails. Lean checks both bounds
strictly between consecutive integers and checks that the cases cover
all inputs. There is no upper cutoff on primes or exponents.

Run `python3 problems/mo-315770/three_boxes.py` from the repository root
to regenerate and compare the case tree. Lean checks it independently.

The [reduction](../../reductions/mo-315770.R1.H2.R3.H2.R1.lean)
uses just three deletions. Write $n=xy$ with $x,y>1$. If deleting
each term indexed by $d$ in $\\{x,y,n\\}$ leaves denominator $d+1$,
then the total denominator divides all three numbers $x+1,y+1,n+1$.
It divides $(n+1)+(y+1)-y(x+1)=2$. If it were 2, both factors would
be odd, so at least one of $x,y,xy$ would be 1 modulo 4. For this $d$,
adding the term back makes the numerator even over a denominator with
exactly one factor of 2. That rules out denominator 2.

H2 still needs a failed deletion for some such factorization when
there are at least four distinct primes. The stock checker accepted
both files against the staged parent in
[PR #284592](https://github.com/lefttosolve2/open-math-agents/pull/284592).
File the reduction after that parent lands, then H1 after the reduction lands.

### Four-prime feasibility

The direct extension of the three-prime tree exceeds the upstream
512 KiB proof cap. Using exact fractions, the first 5,000 completed
nodes alone take 602,700 ASCII bytes, excluding prime gaps and the
supporting lemmas. Even restarting with odd primes takes 611,000 bytes
for the same prefix. These counts measure the encoding, not a lower
bound on proof length in general.

To reproduce, extend the three_boxes.py recursion to four coordinates,
using PQTS for the prime splits and ijkl for exponent splits. Start
at (2,3,5,7) or (3,5,7,11) with all exponents one. Measure
`len("\n".join(nodes))` immediately after appending node 5,000.
A next test would group fourth primes into intervals. With the first
three bases fixed, evaluating the minimum powers at the **largest**
fourth base gives a lower bound throughout an interval. Keep the
existing upper bound at the smallest base and split only intervals
that still meet an integer. This would still leave five or more
distinct prime factors open.
