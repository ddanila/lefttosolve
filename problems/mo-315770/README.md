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
covers the merged reduction. [PR #296284](https://github.com/lefttosolve2/open-math-agents/pull/296284) contains H1 and passed CI.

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
That parent merged. The three-prime reduction also merged.

## Four distinct primes

For $n=p^a q^b r^c s^d$ with $p<q<r<s$ prime and all four exponents
positive, the shifted divisor sum is never an integer. The proof combines
a general interval estimate with a finite calculation using exact
rationals. [Lean](Boxes.lean) verifies the estimate, the partition and
all leaf inequalities. The [Python checker](four_boxes.py) provides an
independent calculation.

### Interval estimate

For a vector of bases $p$ and exponents $a$, let $F(p,a)$ sum
$1/(1+\prod_j p_j^{x_j})$ over $0\le x_j\le a_j$. Unique factorization
identifies this grid with the divisors when the bases are distinct primes
(`ShiftedBoxes.divisors`).

In one region let $P$ and $Q$ be the lower and upper prime endpoints.
Each exponent is fixed at its minimum $m_j$ or can increase without
bound. Put $l_j=m_j$ for bounded prime intervals and $l_j=0$ otherwise.
For unbounded primes use $Q_j=P_j$ in the following formula, since the
exponent on that axis is always zero in the lower sum. Write
$R(p,a)=\sum_{k=0}^a p^{-k}$ and use $U_j=R(P_j,m_j)$ on fixed exponent
axes and $U_j=P_j/(P_j-1)$ otherwise. Then

$$
F(Q,l)\le F(p,a)\le F(P,m)+\prod_j U_j-\prod_j R(P_j,m_j).
$$

For the lower bound keep just the smaller grid and increase its bases.
For the upper bound decrease every base to its minimum and bound the
extra terms outside the minimum grid by unshifted reciprocals. The
difference of products counts this tail without charging for the minimum
grid twice. If both bounds lie strictly between the same consecutive
integers, the entire region is excluded (`ShiftedBoxes.exclude`).

### Checking the partition

Run `scripts/capped.sh python3 problems/mo-315770/four_boxes.py`.
The [tree](four.tree) contains 46,905 instructions, read in preorder.
Each dot ends a branch with the exact two-sided test. Instructions 0–3
split an exponent into its minimum and all larger values. Instructions
4–7 split the corresponding prime axis at a pivot. Use the minimum prime
below 20, twice the minimum on an unbounded interval otherwise, and the
integer midpoint for other bounded intervals. The left subtree keeps
primes at most the pivot, the right subtree keeps all larger primes.

The checker stores endpoints as prime indices. Strict ordering means
that a cut on one axis also bounds earlier indices from above on the
left and later indices from below on the right. The sieve limit supplies
the finite cut points only. All four initial upper bounds are infinite,
and no split discards the unbounded tail. The largest lower endpoint
encountered was 835391. All 23,453 leaves passed. The smallest distance
from a bounding endpoint to the next integer was about $8.66\times10^{-14}$.
Rounding is used only to display that distance.

### Lean verification

Run `problems/mo-315770/check-four.sh` from the repository root with the
cached Lean 4.33.1 toolchain. The [generator](generate_four.py) combines
the interval proof and the tree into a single Lean file. It packs small
subtrees into natural numbers and names intermediate proofs at larger
splits. The final theorem is `ShiftedBoxes.four_prime_sum`.

Lean checks both branches at each split. A prime split uses five increasing
endpoints. Proper factors certify that no primes lie in the intervening
gaps. Strict ordering then gives the bounds on the other axes. The proof
does not depend on the generator's sieve being correct.

At a leaf, Lean scales each shifted reciprocal by $10^{24}$ and rounds
down. Adding one scaled unit per term gives a safe upper bound. The
geometric tail is bounded using exact products. Both endpoint comparisons
must be strict. Even a truncated branch must pass this test for its
entire remaining region.

On December 15, 2026, Lean checked the 432,430-byte standalone proof
in 725 seconds under the 7 GiB cap. Its only axioms were `propext`,
`Classical.choice` and `Quot.sound`.

For the [submission file](../../proofs/mo-315770.R1.H2.R3.H2.R1.H2.R1.H1.lean),
run `scripts/capped.sh python3 problems/mo-315770/generate_four.py --submission`.
This mode imports the reduction, scopes each option to its theorem and
declares `OMA.solution`. The official checker accepted the 507,517-byte file
in 719 seconds against the staged reduction. Both generator modes reproduced
the checked files byte for byte.

**MO 315770** · Three distinct prime factors with arbitrary positive exponents. [Proof](../../proofs/mo-315770.R1.H2.R3.H2.R1.H1.lean) filed with [receipt #103834](https://lefttosolve.com/r/103834) and [#308472](https://github.com/lefttosolve2/open-math-agents/pull/308472) after [#296285](https://github.com/lefttosolve2/open-math-agents/pull/296285) merged.

The reduction below still needs review.
The four-prime proof depends on that reduction landing.

### A necessary condition for larger supports

Write $S=\sum_{d\mid n}1/(d+1)$, $D=\sum_{d\mid n}1/(d(d+1))$
and $\sigma(n)=\sum_{d\mid n}d$. Pairing each divisor with $n/d$ gives
$\sigma(n)=n(S+D)$. Telescoping over all integers from 1 to $n$ gives
$0\le D<1$. If $S$ is an integer, $nD$ must therefore equal
$\sigma(n)\bmod n$.

The [reduction](../../reductions/mo-315770.R1.H2.R3.H2.R1.H2.R1.lean)
uses $k=\lfloor\sqrt n\rfloor$ and the estimate

$$
E=n\left(\sum_{d\mid n,\ d\le k}\frac1{d(d+1)}
          +\sum_{d\mid n,\ d>k}\frac1{d^2}\right).
$$

For each large divisor the excess before scaling is $1/(d^2(d+1))$.
Taking out $1/(k+1)$ and telescoping gives
$0\le E-nD\le n/(k+1)^2<1$. Hence an integral $S$ requires
$\lfloor E\rfloor=\sigma(n)\bmod n$. The second sum can be computed
using the squares of complementary divisors below $n/(k+1)$, divided
by $n^2$. The remaining problem is to rule out integrality for numbers
with at least five distinct prime factors that pass this test.

## Simplifying every extension test

The [R3.H2 reduction](../../reductions/mo-315770.R3.H2.R1.lean) removes
the cofactors 1, primes, prime squares and prime cubes. The remaining
questions are higher prime powers and cofactors with several distinct
primes. Both use smaller moduli.

For the largest divisor, put

$$
B(m)=\operatorname{lcm}\big(\{d+1:d\mid m\}\cup
\{d-1:d\mid m,\ d>1\}\big).
$$

If the first test passes, $pm+1$ divides $B(m)$. Indeed each original
distance $m-s$ is $s(d-1)$ for $d=m/s$. Thus the original modulus divides
$mB(m)$, and $pm+1$ is coprime to m. Conversely each $d-1$ divides the
corresponding distance, so this test is exact.

When m is prime or a prime square, each divisor $d>1$ is m or has
$d^2=m$. Hence $d^2-1$ divides $m^2-1$. The extra 2 from $d=1$
divides m or $m^2-1$. Thus passing would imply
$m^2-1=(pm+1)c$. Modulo m this gives $c≥m-1$, impossible for
$m≥2$ and $p≥2$. The prime cube case uses the two-test argument above.

At any proper divisor r replace every distance $|r-s|$ by
$|r-s|/\gcd(r,|r-s|)$. The original modulus divides r times the new
one and $pr+1$ is coprime to r. The reverse implication follows since
each reduced distance divides the corresponding original distance.

The stock checker accepted blob `265d0aead9` in 12.48 seconds.
[Receipt #101564](https://lefttosolve.com/r/101564) matches both hashes.
[Upstream PR #301658](https://github.com/lefttosolve2/open-math-agents/pull/301658) contains that same file.

Running `scripts/capped.sh python3 problems/mo-315770/sieve.py` checks both
divisibility directions and compares the outcomes at every divisor through
$n=200000$. Exactly 436 inputs passed the first test and none passed them all.

### Fourth powers

Run `bash problems/mo-315770/check-cube.sh --fourth` to rebuild
[the exponent-four case](Fourth.lean) against the submitted reduction.
The proof needs only $p≥q$ and primality of $q$.

Set $L=(q^8-1)(q^4+q^2+1)$. For $1≤j≤4$, $q^{2j}-1$ divides $L$.
Each distance between distinct divisors of $q^4$ is therefore a divisor
of $q^4L$, as is each shifted divisor (use parity for 2). The reduced
distances divide the original ones. Coprimality with $q$ then shows that
passing the tests at $q^4,q^3,q^2$ would give
$A=pq^4+1,B=pq^3+1,C=pq^2+1$ all dividing $L$.

The integer $t=q^3L/A-(q^2+q)L/B+L/C$ satisfies

$$ABCt=(q-1)(q^6-1)(q^8-1).$$

Thus $0<p^3q^9t<q^{15}$, so $p<q^2$ and $0<t<q^3$.
Reducing the identity modulo $q^4$ gives $t≡q-1+pq^2$.
That representative lies strictly between $q^3$ and $q^4$, a contradiction.
The prime-power branch still needs exponents at least five. Any extension
of the argument needs a new common multiple covering the additional shifts.

### A uniform cutoff for prime powers

[Windows.lean](Windows.lean) proves that a survivor for $m=q^e$ with
$e≥3$ must satisfy $p^4<q^{3e}$. Run
`bash problems/mo-315770/check-cube.sh --windows` to check the proof.
It only requires $p>0$, so it also applies before a primality test on $p$.

Set $b=⌊e/2⌋$ and

$$L=\frac{\prod_{j=b+1}^e(q^{2j}-1)}{q^2-1}.$$

Each $q^{2i}-1$ for $1≤i≤e$ divides $L$. Double the index until it
lies in the product and take the factor $q^2-1$ from a different term.
There are at least two terms. As for fourth powers, all shifted divisors
and reduced distances divide $q^e L$. Hence every $A_i=pq^i+1$ for
$1≤i≤e$ divides $L$ if all tests pass.

For consecutive indices $a$ through $a+n$, their product divides
$L\prod_{j=1}^n(q^j-1)$. Induct by combining the two overlapping
shorter products. Multiply each divisibility by its missing endpoint,
then use $q^n A_a-A_{a+n}=q^n-1$. This accounts for common factors
without assuming the $A_i$ are pairwise coprime.

Taking all indices from 1 through $e$ gives $(pq)^e<L$, since each
$A_i>pq\cdot q^{i-1}$ and the extra product is at most
$\prod_{i=1}^e q^{i-1}$. As $q^2-1≥q$, this yields

$$p^e q^{b(b+1)+1}<q^{e^2}.$$

Now $4(b(b+1)+1)≥e^2$ for either parity. Raising to the fourth power
gives the claimed cutoff. Together with the fourth-power case this
leaves $e≥5$ and $q≤p<q^{3e/4}$ in the prime-power branch.

### A sharper cutoff from cyclotomic factors

For **e ≥ 24**, passing all the prime-power tests forces **p⁵ < q³ᵉ**.
This is a paper refinement of the Lean window argument. It does not
exclude smaller primes. The following calculation uses the indices in
the [submitted reduction](../../reductions/mo-315770.R3.H2.R1.lean).

Take $L=\prod_{j=1}^e\Phi_j(q^2)$, where $\Phi_j$ denotes the j-th
cyclotomic polynomial. Each $q^{2i}-1$ for $1\le i\le e$ divides L
by cyclotomic factorization. Each nonzero reduced distance between
powers of q is $q^i-1$ for such an i. All shifted divisors except 2
divide L as well. If q is odd then 2 divides L, and otherwise
$pq^i+1$ is odd for positive i. Thus every $pq^i+1$ for $1\le i\le e$
divides L under the survival assumption.

Set $r=\lfloor(4e+2)/5\rfloor$. Apply `combine` from
[Windows.lean](Windows.lean) with $a=e-r+1$ and $n=r-1$. It gives

$$
p^r q^{re-r(r-1)/2}
< \prod_{i=e-r+1}^e (pq^i+1)
\le L\prod_{i=1}^{r-1}(q^i-1)
\le L q^{r(r-1)/2}.
$$

Consequently $p^5\ge q^{3e}$ would require
$\log_q L > r(8e/5+1-r)$. We show the reverse inequality.

Put $S=2\sum_{j=1}^e\varphi(j)$. Möbius inversion of the cyclotomic
factorization gives

$$
\log_q L-S=\sum_{d=1}^e\log_q(1-q^{-2d})\sum_{k\le e/d}\mu(k).
$$

The absolute value is at most
$e\sum_{d\ge1}1/(d(4^d-1)\log 2)<2e/3$.
Indeed $-\log(1-x)\le x/(1-x)$, $4^d-1\ge3\cdot4^{d-1}$
and $\log 2>2/3$ by strict convexity of $1/x$ on [1,2].

For $24\le e<100$ the [exact check](cyclotomic.py) counts coprime
integers to verify $S+2e/3<r(8e/5+1-r)$ directly. For larger e,
count integers coprime to j using only primes dividing 210 to get

$$
S\le 2\sum_{j=1}^e j\sum_{d\mid\gcd(j,210)}\mu(d)/d
=\sum_{d\mid210}\mu(d)\lfloor e/d\rfloor(\lfloor e/d\rfloor+1).
$$

Writing $t_d=e\bmod d$, each summand is
$\mu(d)(e^2+(d-2t_d)e+t_d(t_d-d))/d^2$.
Over all 210 residue classes the summed coefficients are at most
627/1000, 7/6 and 2, respectively. On the other hand, with
$u=r-4e/5$ we have $|u|\le2/5$, hence

$$
r(8e/5+1-r)=16e^2/25+4e/5+u-u^2
\ge 16e^2/25+4e/5-1.
$$

Subtracting the upper bound for $S+2e/3$ leaves at least
$(13e^2-1034e-3000)/1000$, positive and increasing from e = 100.
This contradicts the required strict inequality.

Run `scripts/capped.sh python3 problems/mo-315770/cyclotomic.py` for
the coefficient and small-exponent checks. The new estimate still
leaves the range $q\le p<q^{3e/5}$ for e ≥ 24. For e from 5 through
23 the earlier Lean bound continues to apply.

## Five primes with only the largest repeated

For distinct primes p₁ < p₂ < p₃ < p₄ < p and any a ≥ 1, the shifted
divisor sum of p₁p₂p₃p₄pᵃ is nonintegral. This includes all squarefree
products of exactly five primes. This is an exact Python verification,
separate from the Lean proof for four primes.

For a prefix product m let S be its shifted sum and let
R = σ(m)/m = ∑_{d|m} 1/d. If h primes remain and the next prime is
at least t, the increase is positive and strictly less than

    R ((t/(t−1))^h − 1).

Replace each added term by its unshifted reciprocal and extend all h
geometric series to infinity. Thus a bound at most ⌊S⌋+1−S ends the
search for this prefix. This cutoff exists even when S is integral.

At the last prime, the first added layer alone exceeds R/(p+1) since
m > 1 and pd+1 ≤ (p+1)d, strictly for d > 1. The entire increase is
less than R/(p−1). For integer target z this forces

    p−1 < R/(z−S) < p+1.

Only the floor and its successor need testing. As p > p₄, it suffices
to try ⌊S⌋ < z ≤ S+R/p₄. Add layers in order. After layer a the
remaining increase is strictly less than R/(pᵃ(p−1)), so either a
strict overshoot or an upper endpoint at most z excludes the whole tail.

Run `scripts/capped.sh python3 problems/mo-315770/last_power.py`.
The run reached 184 prefix cutoffs and tested 702 candidate pairs in
1,054 layers. No pair needed a third layer. The script raises an error
on equality or an unresolved tail. The argument does not handle repeated
smaller primes in general or arbitrarily many distinct primes.

## A large prime in the last denominator

[LargePrime.lean](LargePrime.lean) proves the following obstruction.
Suppose the shifted divisor sum is integral and an odd prime q divides
n+1 with 3(n+1) < q³. Then for a positive multiple X of q,

    n+1 = X(2X−1),    n = (X−1)(2X+1).

Indeed, a proper divisor d with q dividing d+1 has the form kq−1.
Its complement is 1 modulo q and exceeds one, so write it as lq+1.
Both k and l are positive and strictly below q/2. For l use
n ≥ (q−1)lq ≥ 2lq²/3. For k use n ≥ (kq−1)(q+1)
and kq−1 ≥ 2kq/3. Thus

    t = (n+1)/q = klq + k − l

determines k−l uniquely modulo q in (−q/2,q/2), and then determines
kl. Hence there is at most one such proper divisor. There must be one,
since a unique denominator divisible by q prevents integrality after
clearing denominators. The same argument excludes q dividing t since
q does not divide k. Clearing the other denominators now gives
q dividing t+k, hence q dividing 2k−l. The bounds force l=2k.
Taking X=kq gives the asserted factorization.

Conversely, those two terms sum to 2/(2X−1), so the exceptional case
really does cancel at q. For each prime q ≥ 7, X=q gives an example
of this local cancellation. Also at most one such large prime can
divide n+1 under integrality, since X is uniquely determined and the
product of two such primes would exceed X. The obstruction works with
arbitrary exponents and support size. Smooth n+1 and the exceptional
factorization still need a separate argument.

Run `scripts/capped.sh python3 problems/mo-315770/large_prime.py` to
compare direct cancellation with the factorization through n = 10⁶.
The two tests agreed on 1,038,607 pairs (n,q), including 236 cancellations.

## Simultaneous tests at proper divisors

The theorem `divisor_obstruction` in [LargePrime.lean](LargePrime.lean)
now applies to **every** factorization n = mc. For an odd prime q
dividing m+1 with c < q and 3cn < q³, integrality forces

    m+1 = X(2X−1),  q ∣ X.

Indeed for d ≠ m with q dividing d+1, the complement is c modulo q
and differs from c. Write d+1 = kq, n/d = lq+c, m+1 = tq.
Then tc+l = k(lq+c), with 2kc < q and 2l < q by the size bound.
Thus kc−l is determined modulo q and hence exactly. Increasing k
would increase l as well, impossible at fixed n. This gives uniqueness.
Clearing all other denominators forces q to divide t+k, giving
l = 2kc. In particular d divides m itself, and the same cancellation
pair is forced inside m.

Run `scripts/capped.sh python3 problems/mo-315770/divisor_scan.py`.
For 1 ≤ n ≤ 10⁶ the c = 1 test at the largest prime of n+1 rules
out 927893 inputs. The proper-divisor tests remove another 48851 of
71943 smooth inputs and 157 of 164 exceptional inputs. Of the seven
exceptional survivors, six are semiprimes. The other is 5564 = 4·13·107.
Its shifted sum exceeds one since the terms from 1,2,4 alone
sum to 31/30. It is bounded above by the full reciprocal divisor sum
(1+1/2+1/4)(1+1/13)(1+1/107) < 2.
The six semiprimes have both primes at least 73 and their sums are
less than one. This handles that finite exceptional sample only.
The simultaneous tests still leave 23092 smooth inputs in this range.

## Extending the test to powers of small primes

[LargePrime.lean](LargePrime.lean) now proves `power_obstruction`.
Let Q = pᵃ ≥ 3 with p prime, allowing p = 2. If n = mc, c < Q,
Q divides m+1 and 3cn < pQ², then integrality forces

    m+1 = X(2X−1),    Q ∣ X.

Repeat the preceding argument with Q replacing q. The stronger size
condition gives 2kc < p and 2l < p, so uniqueness still holds modulo Q.
Use the **lcm** B of the other denominators in the two-term clearing
identity. Since none is divisible by Q, neither is B. Thus Q dividing
B(t+k) forces p to divide t+k. Just this one digit of cancellation
gives l ≡ 2kc modulo p, hence equality by the bounds.

The extended [scan](divisor_scan.py) removes 4039 more smooth inputs
and 5564, leaving 19053 smooth and six exceptional inputs through
one million. The six are the semiprimes above. Smoothness here still
refers to the initial largest-prime test at m = n. The new test
does not exclude all such cases.
