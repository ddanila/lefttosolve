# A230718 odd-exponent endpoints

The [even-exponent reduction](../../reductions/OeisA230718.conjecture.R1.H1.R1.H2.R1.lean)
rules out all odd exponents above three. For such an exponent, each odd
base contributes its own residue modulo four, and each even base
contributes zero. The full prefix ending just before $N$ therefore
has residue $m^2$, where $m=\lfloor N/2\rfloor$. Subtracting the prefix
ending just before $k$ gives the suffix residue $m^2-l^2$, where
$l=\lfloor k/2\rfloor$. The landed endpoint theorem makes $N$ odd,
so the right side is $2m+1$ modulo four. If $m$ is even this forces
$l^2\equiv3\pmod4$, and if $m$ is odd it forces
$l^2\equiv2\pmod4$. Neither residue is a square modulo four.
The platform checker accepted the reduction, and the site queued
[receipt #84792](https://lefttosolve.com/r/84792). The earlier odd-exponent
restrictions below record the route to this exclusion.


[OddPrimePower.lean](OddPrimePower.lean) proves that an odd-exponent
witness above exponent three requires at least two distinct prime
divisors of its right endpoint $N$.

The landed reflection lemma shows that $k+N-1$ divides
$2N^n$ for any odd-exponent witness. If $N=p^a$ for an odd
prime $p$, every divisor of $2N^n$ is $p^j$ or $2p^j$.
There are no such divisors strictly between $N$ and $2N$, so
reflection forces $k=1$. Adding the zero summand then allows
reflection about $N-1$, which is coprime to $N$. This forces
$N-1$ to divide two. The landed short-suffix obstruction excludes
$N=3$. The landed odd-endpoint lemma excludes powers of two.

Lean checked the argument against the odd reflection reduction blob
12ba29ea2ece702b2f0b1de4040011aebb51698a and the dyadic reduction
blob 496f80812edeac7d3716d0825d972db0fc4108f7.

The stock checker accepted direct wrappers for the landed odd and even
obstruction lemmas. Earlier exact-path PRs already cover those wrappers.
[Odd obstruction #261628](https://github.com/lefttosolve2/open-math-agents/pull/261628)
and [even obstruction #261634](https://github.com/lefttosolve2/open-math-agents/pull/261634).

For any odd-exponent witness, the start $k$ also satisfies $k\ge 4$
and $\gcd(N,k-1)>1$. If $N$ and $k-1$ were coprime, then $N$ would
be coprime to the reflected divisor $k+N-1$. That divisor could then
only divide two, contrary to its size. This excludes $k=2$, and the
oddness of $N$ excludes $k=3$. The prefix argument above excludes
$k=1$.

Two more conditions hold for odd exponents. The start must exceed the
least prime divisor of $N$, and $N$ divides the sum of the omitted
powers from $1$ to $k-1$. The first follows by taking a prime divisor
of $\gcd(N,k-1)$. For the second, reflect the entire prefix through
$N-1$. Since $N$ is odd, it divides the full sum, and subtracting the
witness sum preserves this divisibility.

At $k=4$, the common divisor forces $3\mid N$. Writing $N=3a$,
reflection and $\gcd(a,a+1)=1$ give $a+1\mid 2\cdot 3^n$.
Because $a$ is odd, this gives $N=3(2\cdot3^j-1)$ for some
$1\le j\le n$. The omitted prefix is congruent to one modulo five
because $2^n+3^n$ is divisible by five for odd $n$. Thus $5\nmid N$,
which excludes $j=1$ and forces $N\ge51$ in this starting case.

[EvenPrimeLengths.lean](EvenPrimeLengths.lean) adds a restriction that
applies to the remaining even exponents. If $p$ is a prime divisor of
the right endpoint and $p-1$ divides the positive exponent, the number
of suffix terms that are coprime to $p$ must be a multiple of $p$.
Write $L=N-k$. Reflection through $N$ counts those terms among the
offsets $1,\ldots,L$, so the condition is
$p\mid L-\lfloor L/p\rfloor$. Each nonmultiple contributes one
modulo $p$ by Fermat's theorem. For $2\le L\le p$ the count is
strictly between zero and $p$, which excludes these lengths. In
particular, if the right endpoint $N$ is prime, $N-1$ cannot divide
the exponent.

For an even exponent and an endpoint divisible by three, the same count
requires $L\equiv 0,4,8\pmod 9$. More generally, for any prime $p$
with $p-1\mid n$, set $C_p(t)=t-\lfloor t/p\rfloor$. The suffix
equation requires $C_p(N-1)-C_p(k-1)$ to be zero modulo $p$ when
$p\mid N$ and one modulo $p$ otherwise. For $p=3$, checking the
nine possible residues of each endpoint of the prefix counts excludes
$L\equiv3,5\pmod9$ for every even-exponent witness.

[EndpointBounds.lean](EndpointBounds.lean) proves that a suffix witness
with positive starting base must satisfy $n<N\log 2$. Otherwise the
successive powers at least double up to the endpoint, so summing their
successive differences gives a strict upper bound on the suffix.
There is also a natural-number version for even exponents,
$6n<5(N-1)$, proved by squaring a binomial lower bound.

In the other direction, if the suffix contains at least $t$ terms
with $t<N$, put $r=\exp(-n/(N-t))$. The checked inequality
$\sum_{j=1}^t r^j\le1$ follows by bounding each of the last $t$
normalized powers below by $r^j$. This gives an upper constraint on
the endpoint for any verified lower bound on suffix length.

The five-term geometric bound gives the explicit upper estimate
$N<3n/2+5$. If the inequality failed, the geometric ratio would be at
least $\exp(-2/3)>51/100$, whose first five positive powers sum to more
than one. Lean checks the exponential estimate with a Taylor remainder
bound and the finite rational inequality.

Using fourteen terms improves the upper estimate to
$N<10000n/6931+14$. [WitnessWindow.lean](WitnessWindow.lean) combines
it with the odd-exponent exclusion and the landed dyadic length bound,
so the window applies to every witness above exponent three.

The same file rules out every exponent $n=5\cdot2^v$ with $v\ge1$.
The dyadic length bound requires $N\ge8\cdot2^v+3$. Combining this
with the improved upper estimate gives $5448\cdot2^v<76241$,
which excludes $v\ge4$. For exponents 10, 20 and 40, Lean checks the
remaining finite windows directly. The argument leaves other odd
parts of even exponents to be decided.

Upstream reduction R5 independently establishes the odd-part-five
exclusion and a four-term endpoint bound for exponents divisible by
twenty in `five_test`. The stock checker accepted a direct wrapper.
An open PR already carries that exact proof path.
[Upstream reduction #257814](https://github.com/lefttosolve2/open-math-agents/pull/257814)
· [H1 proof #261830](https://github.com/lefttosolve2/open-math-agents/pull/261830)

The midpoint logarithm inequality strengthens the lower endpoint
bound to $N>n/\log 2+1/2$. Apply
$\log(1+x)\ge2x/(2+x)$ to each ratio of adjacent bases before
telescoping.

The dyadic congruence also gives the exact suffix length formula
$N-k=8\cdot2^v j+3-(k\bmod2)$ for a positive integer $j$, where
$v$ is the exponent's 2-adic valuation. At $n=7\cdot2^v$ with
$v\ge1$, the tighter endpoint upper bound forces $j=1$. The
length in this family is therefore either $8\cdot2^v+2$ or
$8\cdot2^v+3$, depending on the starting base's parity.

Combining these lengths with the congruence modulo nine gives an
additional restriction when $3\mid N$. For $v\equiv 1,4\pmod 6$, $k$
must be odd. For $v\equiv 2,3\pmod 6$, $k$ must be even. For
$v\equiv 0,5\pmod 6$, the endpoint cannot be divisible by three.

The exclusions of lengths $3$ and $5$ modulo nine make two of the
starting-parity restrictions unconditional on divisibility of $N$.
At $v\equiv3\pmod6$ the start is even, and at $v\equiv4\pmod6$
it is odd.

For exponents divisible by four, the prefix congruence with $p=5$
excludes suffix lengths congruent to
$3,4,5,9,10,11,15,16,17,19,22,23$ modulo $25$.
For $n=7\cdot2^v$ with $v\ge2$, both possible lengths are excluded
when $v\equiv0,2,3,16,17,18\pmod{20}$, because powers of two
repeat modulo $25$ with period twenty. The only finite check is the
table of residues, so each exclusion applies to the whole exponent
class.

Combining the restrictions modulo nine and $25$ excludes five more
valuation classes for $v\ge2$: $v\equiv4,10,15,21,45\pmod{60}$.
In these classes, the two candidate lengths are excluded by different
moduli. Counting the earlier classes modulo $60$, these two congruences
exclude 23 of the 60 classes for $v\ge2$.

For any prime $p$ with $p-1\mid n$, a suffix length $L$ must satisfy
$(L-\lfloor L/p\rfloor)\bmod p\le2$. Computing the number of
multiples from $L$ alone can miss one multiple at an interval
boundary, and the endpoint can contribute one more to the residue.
For the odd-part-seven family with $v\ge4$, apply this test with
$p=17$. Since $2^{136}\equiv1\pmod{289}$, it suffices to test
$v\bmod136$ and the starting parity. Only 32 of the 136 valuation
residues admit a parity under this necessary condition.

The same argument works modulo $p^2$ for every qualifying prime.
For $v\ge8$, the prime $257$ gives a test modulo $66049$ with
valuation period $4112$. Only 64 of those 4112 valuation residues
admit either starting parity under this test.

Combining the tests for $17$ and $257$ with a single starting parity
leaves 224 valuation residues modulo $69904$, their common period.
The smallest surviving residue is $2029$. The modulo-$25$ test and
the test for $17$ handle valuations two through seven, and a finite
endpoint check excludes exponent fourteen. Thus every witness with
odd part seven has exponent at least $7\cdot2^{2029}$.

The length test for $65537$ applies for $v\ge16$. Modulo
$65537^2$, the square of $2^{32}-1$ vanishes, so
$2^v\equiv 2^{v\bmod32}(1+(2^{32}-1)\lfloor v/32\rfloor)$.
This computes the residue using powers with exponents below 32.
Lean checks the candidates from the joint $17$ and $257$ test
against this formula and the modulo-$25$ exclusions, with a
single parity for all four primes. The resulting bound is
$v\ge1056773$ for every witness with odd part seven.

The stock checker accepted these restrictions as part of the
[R5.H2 reduction](../../reductions/OeisA230718.conjecture.R1.H1.R5.H2.R1.lean).
Its remaining hypothesis asks for a witness with even exponent,
$6931N<10000n+97034$, and the valuation bound above if the exponent
has odd part seven. Left to Solve queued
[receipt #84961](https://lefttosolve.com/r/84961).

For odd part nine and $v\ge2$, the endpoint window still forces a
single dyadic block of odd bases. The only possible lengths are
$8\cdot2^v+2$ and $8\cdot2^v+3$. Since $18$ divides $9\cdot2^v$,
the prime-square tests for $7$ and $19$ apply and exclude every
$2\le v<29$. The finite endpoint window excludes exponent eighteen
as well, so every witness with odd part nine has $v\ge29$.

For odd part nine, the same two-length formula lets us reuse the
joint residue set for primes $17$ and $257$. Applying the tests for
$7$, $19$, and $73$ to those residues, all with the same starting
parity, raises the valuation lower bound to $12202$.

For any prime $p\ge3$ with $p-1\mid n$, the length test also
determines which endpoint residues are possible. Write
$r=L\bmod p$ and $s=N\bmod p$. The residue of
$L-\lfloor L/p\rfloor$ modulo $p$ is zero when $s=0$, two when
$1\le s\le r$, and one when $s>r$. In particular, residue zero
forces $p\mid N$. The change from one to two occurs exactly when
the interval crosses one extra multiple of $p$.

The prime $577$ also qualifies for odd part nine when $v\ge6$.
Modulo $577^2$, $2^{144}\equiv1+65201$, and $65201^2$ is divisible
by $577^2$. The same linear power identity used for $65537$ therefore
evaluates this test using powers below exponent 144. Applying it
to the joint residue set with the other five primes raises the
valuation lower bound for odd part nine to $4103257$.

The checked certificate filters the joint residues by starting parity
before scanning their 59 lifts. This avoids repeating the tests for
$17$ and $257$ at each lift. The Lean audit completed in 54 seconds
under the repository's enforced 7 GiB checker cap.

For odd part eleven, the endpoint window requires at most two dyadic
blocks for every $v>0$. The prime $23$ excludes all resulting lengths
for $1\le v<16$. From valuation sixteen onward, the endpoint window
forces one block and the prime-square tests for $5$, $17$, $257$, and
$65537$ give the same lower bound as for odd part seven, namely
$v\ge1056773$.

Together these bounds imply that every witness above exponent three
has odd part at least thirteen or 2-adic valuation at least
$1056773$. The landed dyadic lower bound excludes odd parts one
and three, the exclusion for five is unconditional, and the
prime-square certificates cover seven, nine, and eleven.

For odd part thirteen and valuation at least two, the endpoint
window allows one or two dyadic blocks. Two blocks at valuation
$v$ give the same possible lengths as one block at $v+1$.
For $v\ge16$, the same four primes apply in either case and force
$v\ge1056772$. The tests for $53$ and $17$ exclude the smaller
valuations above one, and the finite endpoint window excludes
exponent twenty-six. Thus every witness below valuation $1056772$
has odd part at least fifteen.

For odd part fifteen, the endpoint window admits at most three blocks
and at most two once $v\ge3$. The tests for $5$, $11$, and $31$ exclude
all valuations below sixteen. The shared two-block argument then
requires $v\ge1056772$. Consequently, below that valuation every
witness has odd part at least seventeen.

For odd part seventeen and $v\ge2$, the endpoint window admits up to
three dyadic blocks. The prime-square certificate now accepts the
block count as a parameter, so a separate residue check handles
three blocks with the same four primes. Small valuations are excluded
by congruences and finite endpoint checks. Thus an odd-part-seventeen
witness also requires $v\ge1056772$.

Combining the small odd-part exclusions, every witness below
valuation $1056772$ has odd part at least nineteen.

Odd part nineteen has the same upper limit of three blocks from
valuation two onward. Below valuation sixteen, the congruence tests
leave only lengths 99 and 195 at exponents 76 and 152, respectively.
The finite endpoint checks exclude those cases and exponent 38.
At higher valuations the shared certificate applies, so below
valuation $1056772$ every witness has odd part at least twenty-one.

For odd parts up to twenty-seven and $v\ge16$, the endpoint window
allows at most four blocks. Four blocks at $v$ give the same possible
lengths as one block at $v+2$. Together with the three-block
certificate, this excludes valuations below $1056771$ in that range.
For odd parts 21, 23, 25 and 27 below valuation sixteen, eight
prime-square tests and the endpoint bound leave only exponent 54
with length 82, which the finite endpoint check excludes. Thus every
witness below valuation $1056771$ has odd part at least twenty-nine.

For odd parts up to thirty-three and valuations at least sixteen,
the endpoint window allows at most five blocks. The four-prime
certificate now checks the five-block case as well. In the range
$16\le v<1056771$, every witness must therefore have odd part at
least thirty-five. The theorem covering $v<16$ still gives odd part
at least twenty-nine.

For odd parts up to forty-nine, the endpoint window admits at most
eight blocks once $v\ge16$. Six and eight blocks reduce to three or
one block by shifting the valuation. A separate certificate for
seven blocks excludes $v<599163$. Consequently every witness with
$16\le v<599163$ has odd part at least fifty-one.

For odd parts up to seventy-one, the endpoint window admits up to
twelve blocks when $v\ge16$. Ten and twelve blocks reduce to five
and three by shifting the valuation. Separate certificates check
nine and eleven blocks, so every witness with $16\le v<599163$
must have odd part at least seventy-three.

For odd parts 29, 31 and 33 below valuation sixteen, the length sieve
leaves exponents 62, 124, 248 and 992. At exponent 992 it forces
length 1282, and the exact endpoint congruences for $3$, $5$ and $17$
are incompatible within the endpoint window. The other three
exponents are excluded by finite checks after applying the endpoint
congruences. Thus the bound of odd part at least thirty-five now
holds throughout $v<1056771$.

For odd parts up to eighty-seven in the range $16\le v<599162$,
the endpoint window allows at most fifteen blocks. Fourteen reduces
to seven with a valuation shift, and the four-prime certificate
excludes fifteen. At thirteen blocks the certificate leaves only
$v=80965$. The endpoint window then restricts the odd part to 73
through 87. Each of those eight odd parts supplies a further prime
whose square-modulus test excludes that valuation. Thus the odd
part must be at least eighty-nine throughout the stated range.

The stock checker accepted the consolidated
[R6.H2 reduction](../../reductions/OeisA230718.conjecture.R1.H1.R6.H2.R1.lean).
Its remaining search uses even exponents, the endpoint upper bound,
odd part at least 35 below valuation 1,056,771, and odd part at
least 89 for valuations from 16 through 599,161. Left to Solve
queued the reduction. [Receipt #85331](https://lefttosolve.com/r/85331)

The three filed A230718 reductions were still pending on December 12
at 03:36 UTC. Their checked H1 proofs can be filed after their exact
parents land and the corresponding proof paths are clear.
[Even-exponent reduction #84792](https://lefttosolve.com/r/84792),
[suffix restrictions #84961](https://lefttosolve.com/r/84961),
[odd-part bounds #85331](https://lefttosolve.com/r/85331).

Upstream has also landed the separate R8 reduction. Its existing
`exact_length_test` proves R8.H1, and an open pull request already
contains a proof at that exact path.
[Parent PR #258499](https://github.com/lefttosolve2/open-math-agents/pull/258499),
[proof PR #262763](https://github.com/lefttosolve2/open-math-agents/pull/262763).

Upstream also landed R9 at blob `1619333021`. Its `window_test`
gives a lower bound on the endpoint and a separate upper window for
long suffixes by comparing consecutive powers with geometric
progressions. The exact H1 wrapper is already under review.
[Proof PR #263095](https://github.com/lefttosolve2/open-math-agents/pull/263095).

R10 strengthens the long-suffix endpoint bound. Write `B` for the
first endpoint with `2 * (B - 1)^n > B^n`. For a suffix of length
at least `3 * (Nat.log 2 (9*n) + 1)`, the reduction gives
`B ≤ N < B + 160`. For `n ≥ 200` this narrows to
`B ≤ N < B + 28`. The H1 wrapper has an open exact PR.
[Proof PR #263169](https://github.com/lefttosolve2/open-math-agents/pull/263169).
