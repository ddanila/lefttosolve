# A205989 and isolated remainders

[Wilson's conjecture](https://oeis.org/A205989) concerns the least denominator whose reciprocal contains every block of $n$ decimal digits. Put $N=10^n$, with $n≥1$. The [reduction](../../reductions/oeis-a205989.R1.lean) and [long division proof](../../proofs/oeis-a205989.R1.H1.lean) give two implications for every positive denominator $k$.

* If $k≥N$ is prime with 10 a primitive root, every block occurs.
* If every block occurs and $2k<3N$, then $k≥N$ is prime with 10 a primitive root.

Thus the least candidate prime $p$ in the statement is the least denominator whenever $2p≤3N$. The proof uses no bound on $n$. In the remaining H2, a counterexample must have a smaller denominator $k$ with $3N≤2k<2p$. The statement assumes a least candidate exists. Existence alone gives no upper bound on the gap to it.

## Proof

After $i$ digits, let $r=10^i\bmod k$. The next $n$ digits encode $\lfloor Nr/k\rfloor$. The H1 proof constructs a bijection from integers below $N$ to words of length $n$, preserving leading zeros. It includes $i=0$ and makes no periodicity assumption.

For a candidate prime $p$, the powers of 10 visit every nonzero residue. Given a block $a<N$, use $r=\lfloor ap/N\rfloor+1$. Since $p>N$, this gives $ap<Nr<(a+1)p$ and $0<r<p$.

Conversely, assume all blocks occur and $2k<3N$. Block $N-1$ requires $N(k-r)≤k$. Hence $k≥N$ and $r=k-1$. This cannot be the initial remainder 1. The power of 10 giving this remainder is coprime to $k$, so 10 is also coprime to $k$.

Suppose $k=dm$ with $d,m≥2$. Choose $j<m$ such that $Nj\bmod m=\lfloor m/2\rfloor$ using the inverse of $N$ modulo $m$. Let $a=\lfloor Nj/m\rfloor$. Then

$$k/3 ≤ N(dj)-ak ≤ 2k/3.$$

Since $2k/3<N$, the two adjacent integers $dj-1$ and $dj+1$ lie strictly outside the interval $[ak/N,(a+1)k/N)$. Its only integer is $dj$, a multiple of $d$. No power of 10 modulo $k$ can equal that remainder. This rules out every composite, including prime powers for which counting distinct remainders alone would be insufficient.

Finally the order of 10 modulo the prime $k$ divides $k-1$ and is at least $N$ by counting blocks. A proper divisor is at most $(k-1)/2<N$, so the order is $k-1$.

## From the first candidate to a bounded search

The [second reduction](../../reductions/oeis-a205989.R1.H2.R1.lean) refines the remaining H2. It settles the one-digit case and excludes any counterexample with
$p+\lfloor\sqrt p\rfloor≤2N+1$. Here $p$ is the least candidate prime. For $n=1$, the candidate 17 gives $p≤17$, so this bound applies.

Suppose a smaller covering denominator $k<p$ exists. If $k<2N$, the last block still forces coprimality with 10. A prime denominator would have to be a candidate by the same order argument. For a composite write $k=dm$ with $d$ its least prime factor. Choose $j$ as before. Now the distance from $N(dj)$ to the left endpoint $ak$ is at most $k/2$, and the distance to the right endpoint is at most $(k+d)/2$. The right endpoint is excluded. Thus $k+d≤2N$ still isolates the nonunit and is impossible. Since $d≤\sqrt k$ and $k≤p-1$, we obtain the stated threshold. If $k≥2N$ the threshold follows directly.

### An explicit covering denominator

Let $K$ be the first power of seven strictly greater than $2N$, so $K≤14N$. Every block occurs in $1/K$. Indeed, 10 has order six modulo seven and $10^6-1$ is divisible by seven exactly once. Lifting the exponent gives
$v_7(10^{6m}-1)=1+v_7(m)$ for positive $m$. Therefore 10 has order $6·7^a$ modulo $7^{a+1}$ and hits every unit. Each interval $[bK/N,(b+1)K/N)$ contains the two consecutive integers immediately above $bK/N$. At least one is a unit.

Consequently $p>K$ would itself disprove minimality. The theorem `necessary` proves $p≤K$ from the original remaining obligation. The new H1 asks for this necessary prime bound. H2 asks to eliminate the remaining denominators below both $p$ and $K$ when $p$ exceeds the threshold above. These two statements still range over all $n≥2$. The finite bound for each $n$ does not give a uniform proof of either.

## Exact criterion below twice the block count

[ShortCover.lean](ShortCover.lean) proves an equivalence for every $n≥1$
and $0<k<2N$, where $N=10^n$. All blocks occur in the remainder formula
if and only if the following conditions hold together.

* The denominator is a prime power $k=p^m$ with $m≥1$, coprime to 10.
* The order of 10 modulo $k$ equals $φ(k)$.
* The spacing satisfies $2N<k+p$.

For necessity, the last block forces coprimality. The order must be at
least $N$ and divides $φ(k)<2N$, so it equals $φ(k)$. This makes the
unit group cyclic. Mathlib's classification for odd moduli forces a prime
power since $k≥N>1$. The isolated remainder argument above gives the
spacing for composite $k$. For prime $k$ it follows from $N<k$.

For sufficiency, fix a block $b<N$ and put $r=⌊bk/N⌋+1$.
Then $t=Nr-bk$ lies in $[1,N]$. If $p$ divides $r$, it divides $t$.
Since $k$ is odd, $2t≠k$. A positive difference $2t-k$ would be a
multiple of $p$ smaller than $p$, so $2t≤k-p$. Hence $t+N<k$ and
$r+1$ still lies in the same block. In either case we have a unit
in the desired interval, and maximal order ensures a power of 10 hits it.

For a composite denominator the theorem `short_list` gives
$2≤m≤⌊\log_2(2N)⌋$ and $p=⌊(2N)^{1/m}⌋$, since
$p^m<2N<p^m+p≤(p+1)^m$. This leaves at most one base per exponent.
Direct enumeration of the decimal orbits for all 2,217 denominators
in the three ranges $n=1,2,3$ agreed with the criterion, giving
2, 8 and 56 covering denominators respectively.

Replay with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false ShortCover.lean`
in a Lean 4.33.1 mathlib project containing the file. The result is a
standalone research lemma. It leaves open whether a surviving power
can precede the first candidate prime, and the range $k≥2N$ still needs
a separate argument.

## Halving even denominators below 4N

The theorem `halve` in [ShortCover.lean](ShortCover.lean) proves that
if $2q<4N$ covers every block, then $q$ covers every block too.
Thus a least covering denominator below $4N$ must be odd. In fact it is
coprime to 10 by `least_coprime`. The last block needs a remainder
within $k/N$ of $k$, and every common divisor of 10 and $k$ divides
that distance in remainder units. A factor of 5 therefore forces $k≥5N$.

For $k=2q$ the same argument gives $q≥N$. The initial block is zero.
All positive blocks therefore occur in the tail, where the digits are
those of $5/q$. Since $q<2N$, the last block requires remainder $q-1$.
This remainder cannot come from the starting numerator 5 because
$q≥N≥10$. Hence 10 is coprime to $q$.

The order of 10 modulo $q$ is at least $N-1$ by counting the positive
blocks. When $q≤2N-2$, this exceeds half of $φ(q)$, so the powers of
10 run through all units, including 5. At the boundary $q=2N-1$,
the identity $10^{n+1}=5q+5$ gives the required remainder directly.
Thus the expansion of $1/q$ contains the tail of $1/(2q)$. Its first
block is zero because $q$ is odd and $q≥N$.

Run `scripts/capped.sh python3 problems/a205989/check.py` from the
repository root to check all 4,437 denominators below $4N$ for the
first three block lengths. The 66 even covering cases all passed
halving. The argument leaves odd candidates in $[2N,4N)$ open.

## Restricting odd denominators below four times the block count

For $n≥1$ and $N=10^n$, the new `odd_classification` and
`least_classification` theorems in [ShortCover.lean](ShortCover.lean)
give two possibilities for an odd covering denominator $k<4N$.
The same alternatives hold for the least covering denominator in this
range by the halving theorem.

* $k$ is a prime power.
* $k=ab$ for coprime prime powers $a,b>1$. Then
  $\gcd(φ(a),φ(b))=2$ and the decimal period is
  $\operatorname{lcm}(φ(a),φ(b))=φ(k)/2$.

The last block excludes a factor of five, so an odd cover is coprime
to ten. Every positive period of its remainders is at least $N$ since
each starting position supplies one block. For a coprime split into
factors greater than two, Euler's theorem gives the least common
multiple of their totients as a period. Both totients are even. If
their gcd were at least four, this period would be at most $φ(k)/4<N$.
Thus the gcd is two. The period $φ(k)/2$ is smaller than $2N$, so no
proper divisor can be the order of ten.

With three pairwise coprime factors greater than two, the first two
already give an even period at most half their product of totients.
Taking its least common multiple with the third totient saves another
factor of two, again impossible. Extracting the full power of the
least prime twice gives precisely such a split whenever at least
three distinct primes divide $k$.

The orbit scan in [check.py](check.py) found no odd cover with two
prime-power components for $n=1,2,3$. This leaves the general
two-component case open. The classification also permits a single
prime power and does not bound the first candidate prime.

## Testing blocks by power residues

The theorem `local_criterion` in [ShortCover.lean](ShortCover.lean)
applies to any positive $k<BN$ coprime to ten. Write $D$ for the
multiplicative order of ten modulo $k$ and $m=φ(k)/D$. Coverage is
equivalent to $m<B$ together with the following test for each $0≤a<N$.

1. Start at $r_0=⌈ak/N⌉$. Consider $r=r_0+j$ for $0≤j<B$, retaining
   only $r<k$ with $⌊Nr/k⌋=a$.
2. At least one retained remainder must satisfy
   $r≡10^e w^m\pmod k$ for some $0≤e<m$ and some unit $w$ modulo $k$.

Indeed, the block interval has length $k/N<B$. Coverage forces $D≥N$,
so $m<B$. In the unit group the subgroup generated by ten has index
$m$, hence contains the $m$-th power of every unit. Conversely, writing
an exponent as $e+mi$ gives the representation with $w=10^i$.

For the two-component case below $4N$ this tests at most four remainders
for a square or ten times a square among units. Taking $B=14$ covers
all coprime denominators in the second reduction's search interval.
The bound counts candidate remainders per block, not the cost of solving
the power congruences.

[check.py](check.py) independently computes the order from divisors of
$φ(k)$ and constructs the power residues. It matched complete decimal
orbits for all 6,216 coprime cases with $n=1,2,3$ and $1≤k<14N$.
It uses $B=4$ below $4N$ and $B=14$ above that cutoff. This check
does not exclude larger counterexamples.

## Removing factors of two and five below 14N

For $n≥2$, let $k<14N$ be a covering denominator and put
$d=\gcd(10000,k)$, $q=k/d$ and $c=10000/d$. After the first four
starting positions the remainders come from $c/ q$. Thus at most
$4+q$ blocks occur. Since $N≥100$, this gives $d<15$. The only
divisors of 10000 that small are 1, 2, 4, 5, 8 and 10. For each,
$10$ divides $c$, so $\gcd(c,q)=1$ implies $\gcd(10,q)=1$.
This proves that $d$ contains every factor of two and five from $k$.

Write $D$ for the order of ten modulo $q$ and $m=φ(q)/D$.
The sharper count $N≤4+D$ gives $dm≤14$ because
$dmD=dφ(q)≤k<14N$. The theorem `shifted_criterion` gives an exact
test. Check the first four positions directly. For every other block,
use the previous residue test with denominator $q$, fourteen candidate
remainders and the congruence $r≡c·10^e w^m\pmod q$.

If $m=1$, every unit modulo $q$ occurs in the expansion of $1/q$.
The theorem `remove_full` proves that $q$ already covers all blocks.
For a block in the upper half, its position $i$ in $1/k$ satisfies
$d∣10^i$. Indeed $q≥N-4≥96$, so the first two positions are too
small. At $i=2$ only $d=8$ could fail divisibility, and then
$100/k<1/2$. For $i≥3$ divisibility holds in every case.
Cancelling $d$ yields a unit remainder for $q$. Reflecting $r$ to
$q-r$ exchanges blocks $a$ and $N-1-a$, since $Nr/q$ cannot be an
integer for these unit remainders. This gives the lower half as well.

Consequently `least_split` restricts the least cover to the following
cases. The ranges are necessary conditions only.

| Decimal factor $d$ | Possible index $m$ |
| --- | --- |
| 1 | 1 through 13 |
| 2 | 2 through 7 |
| 4 | 2 or 3 |
| 5 | 2 |

For $d=1$ the original unshifted criterion sharpens $m≤14$ to $m<14$.
The scan in [check.py](check.py) matched complete orbits on all 15,398
denominators below $14N$ for $n=2,3$. In 690 cases with $d>1$ and
$m=1$, the smaller denominator also covered every block.

## Eliminating the factor five

The stronger theorem `least_decimal_part` narrows the preceding table
for every $n≥2$ and least covering denominator $k<14N$.

| Decimal factor $d$ | Remaining index $m$ |
| --- | --- |
| 1 | 1 through 13 |
| 2 | 2 through 6 |
| 4 | 3 |

At index two, every square of a unit modulo $q$ is a power of ten.
In particular $25$ is a power of ten. For $5q$, the first block is
zero and the rest come from $2/q$. For $2q$, the first block is also
zero and the rest come from $5/q$. The identity $2·25=5·10$ puts
both numerators in the same orbit. Thus $5q$ cannot be least.

For $4q$ at index two, all blocks starting after the first two
positions come from $25/q$, so they occur in $1/q$. The period $D$
satisfies $D≥N-4$ and $2D=φ(q)$, making $q≥2N-8$. Thus the first
two positions can only give blocks zero and one. Zero already occurs
in $1/q$, so at least $N-1$ blocks occur there and $q≥2N-1$.
At equality, multiplying the square remainder 4 by $N$ gives
remainder 2, which produces block one. For $2N<q≤5N/2$ the remainder
4 itself gives block one. For larger $q$ both initial positions of
$1/(4q)$ give zero, so the tail must contain block one. This proves
`remove_four`.

Finally, $2q$ must produce every positive block in its periodic tail,
so $D≥N-1$. If $m=7$, evenness of $φ(q)=7D$ makes $D$ even, hence
$D≥N$. This contradicts $2q<14N$.

## Eliminating the factor four by cubic residues

[ShortCover.lean](ShortCover.lean) proves `remove_four_three` and
`least_no_four`. For $n≥2$, a least covering denominator below $14N$
is coprime to ten or has the form $2q$ with $q$ coprime to ten and
index $2≤m≤6$. The index-three case for $4q$ was the last obstacle
to this restriction.

Suppose $4q$ covers and $3D=φ(q)$. The prefix bound gives $D≥N-4$,
so $4q>10N$. Both initial positions give zero. Every positive block
therefore occurs in the orbit of $25/q$, giving $D≥N-1$. Since $φ(q)$
and $N$ are even, $D≥N$. Consequently $3N<q<7N/2$.

Let $H$ be the subgroup generated by ten in the units modulo $q$.
If $2∈H$, then $5∈H$ and $25∈H$, so $1/q$ covers too. Otherwise
the class of two generates the quotient of order three. Label a unit
by the exponent of two in this quotient. Labels add modulo three,
with $C(2)=1$, $C(5)=2$ and $C(25)=1$.

### Thirteen forced choices

For the rows below, choose $0≤z<t$ with $-zq≡y\pmod t$. This is
possible because $t$ divides 100. The positive block $zN/t+b$ is
covered by a remainder $r$ in $25H$. Put $s=tr-zq$. Multiplying
the block inequalities by $t$ gives

$$3tb<s<7t(b+1)/2,\qquad s≡y\pmod t,\qquad C(s)=C(t)+1\pmod3.$$

For $b=0$, positivity of $s$ follows from $y>0$. Each row must
contain a unit with the stated label. No label rule is needed for
nonunits.

| t | b | y | Possible s | Required label |
|---|---|---|---|---|
| 1 | 1 | 0 | 4, 5, 6 | 1 |
| 1 | 2 | 0 | 7, 8, 9, 10 | 1 |
| 2 | 1 | 1 | 7, 9, 11, 13 | 2 |
| 1 | 3 | 0 | 10, 11, 12, 13 | 1 |
| 5 | 0 | 2 | 2, 7, 12, 17 | 0 |
| 10 | 0 | 9 | 9, 19, 29 | 1 |
| 2 | 4 | 1 | 25, 27, 29, 31, 33 | 2 |
| 4 | 2 | 1 | 25, 29, 33, 37, 41 | 0 |
| 5 | 2 | 4 | 34, 39, 44, 49 | 0 |
| 20 | 0 | 17 | 17, 37, 57 | 2 |
| 20 | 0 | 1 | 1, 21, 41, 61 | 2 |
| 10 | 1 | 1 | 31, 41, 51, 61 | 1 |
| 25 | 0 | 1 | 1, 26, 51, 76 | 2 |

The first two rows force $C(3)=0$ and $C(7)=1$. Row five forces
$C(17)=0$. Rows three, four and nine then give $C(11)=1$ and
$C(13)=2$. Row thirteen forces $C(19)=0$. Continuing with rows six,
seven, ten, eight and eleven gives labels $1,2,2,0,2$ respectively
for $29,31,37,41,61$. Row twelve now has labels $2,0,0,2$, none
equal to one. Lean checks the interval bounds, the unit conditions
and the entire contradiction for arbitrary $n≥2$.

## Twice an odd denominator

For $n≥2$, `least_coprime_five` improves the unconditional coprimality
range for a least cover from $4N$ to $5N$. Here are the two new
transfers in [ShortCover.lean](ShortCover.lean).

### Index two below 5N

Suppose $2q$ covers and $2D=φ(q)$, where $q$ is coprime to ten.
Below $4N$ use the earlier halving result. Otherwise $2N<q<5N/2$.
All positive blocks come from $5/q$. Write $H$ for the subgroup of
units generated by ten. The block one requires either 3 or 4 in $5H$.
Applying the interval argument with $(t,b,y)=(5,0,3)$ gives either
3 or 8 in $25H$. Both 4 and 25 belong to $H$ because they are squares.

If 4 lies in $5H$ or if 3 belongs to both cosets, then $5∈H$. If 8
lies in $25H$, then $8∈H$, so $2=8/4∈H$ and $5=10/2∈H$. In every
case $1/q$ covers the positive blocks and its initial block is zero.

### Index three below 8N

Suppose $2q$ covers and $3D=φ(q)$. The positive blocks require
$D≥N-1$. Evenness of $D$ gives $D≥N$ and therefore $3N<q<4N$.
Assume $2∉H$ and use the same three labels as in the factor-four
proof. The final block requires a remainder $r$ with $1≤q-r≤3$.
Its square satisfies $(q-r)^2≡25·10^{2i}\pmod q$ for some $i$,
so its label is one. This forces $q-r=3$ and $C(3)=2$.

Now the interval argument uses $3tb<s<4t(b+1)$ and the required
label is $C(t)+2$ modulo three because the numerator is five.

| t | b | y | Possible s | Required label |
|---|---|---|---|---|
| 1 | 2 | 0 | 7, 8, 9, 10, 11 | 2 |
| 2 | 1 | 1 | 7, 9, 11, 13, 15 | 0 |
| 1 | 3 | 0 | 10, 11, 12, 13, 14, 15 | 2 |
| 5 | 0 | 3 | 3, 8, 13, 18 | 1 |
| 10 | 0 | 7 | 7, 17, 27, 37 | 2 |
| 5 | 1 | 2 | 17, 22, 27, 32, 37 | 1 |
| 20 | 0 | 17 | 17, 37, 57, 77 | 0 |
| 25 | 0 | 13 | 13, 38, 63, 88 | 0 |

Row four forces $C(13)=1$. The first three rows then give $C(11)=2$
and $C(7)=0$. Row eight forces $C(19)=2$. Rows five and six require
17 and 37 to carry labels one and two in some order. Row seven now
has no possible unit of label zero. Thus $2∈H$, giving $5∈H$ and
coverage by $1/q$.

For a least cover with $k=2q<14N$, index two now requires $k≥5N$
and index three requires $k≥8N$. The higher-index cases and the
general coprime search remain open.

### Reflection at index two

Suppose $q>2N$, $q$ is coprime to ten and $2q$ covers. Every positive
block occurs among the remainders in $5H$, where $H$ is generated by
ten modulo $q$. If $-5∈H$, negating these remainders puts them in $H$.
No unit remainder lies on a block boundary, so negation takes block
$a$ to $N-1-a$. For the missing last block, $-2=10/(-5)∈H$ and
$q-2$ lies in that block. Thus $q$ covers (`reflect_tail`).

If $q$ fails to cover, both $5$ and $-5$ lie outside $H$ since the
positive shift would also give coverage, with remainder one for block
zero. At index two they belong to the same coset. Their ratio gives
$-1∈H$ (`index_two_sign`). In particular, a least cover in the remaining
index-two range requires an orbit containing $-1$ and excluding $5$.

### Six quadratic conditions below 29N/5

For n ≥ 2, **a least covering denominator k with 5k < 29N is
coprime to ten**. The theorem `least_coprime_extended` in
[ShortCover.lean](ShortCover.lean) extends the previous cutoff of 5N.
The prime bound and the general coprime case are still open.

It suffices to treat 5N ≤ k < 29N/5. If k shares a factor with ten,
`least_no_four` gives k = 2q, with q coprime to ten and the index of
H = ⟨10⟩ in the units modulo q at least two. The order is at least N−1.
Index at least three would give q ≥ 3(N−1) > 29N/10. Thus the index
is two. Since q is odd and 4 divides N, we have 5N < 2q.

Suppose 2 is outside H. Label a unit by 0 in H and 1 outside it.
Labels add modulo two, and both 2 and 5 have label 1. In each row
choose z in [0,t) with −zq ≡ y modulo t. The positive block zN/t+b
comes from a remainder r in 5H. Thus s = tr−zq is a unit with

    5tb < 2s,    10s < 29t(b+1),    s ≡ y mod t.

The required label of s is the label of t plus one modulo two.
Only the chosen s and its factors need to be units.

| t | b | y | Possible s | Required label | Consequence |
|---|---|---|---|---|---|
| 10 | 0 | 9 | 9, 19 | 1 | C(19) = 1 |
| 25 | 0 | 24 | 24, 49 | 1 | C(3) = 0 |
| 25 | 1 | 20 | 70, 95, 120 | 1 | C(7) = 1 |
| 50 | 0 | 28 | 28, 78, 128 | 0 | C(13) = 1 |
| 50 | 0 | 46 | 46, 96 | 0 | C(23) = 1 |
| 50 | 1 | 30 | 130, 180, 230, 280 | 0 | Impossible |

The final four choices are 10·13, 5·6², 10·23 and 40·7. Every
one has label 1 if it is a unit. Therefore 2 belongs to H, so
5 = 10/2 does too. The positive blocks all occur for 1/q, and
its initial block is zero. This proves the index-two transfer
`remove_two_extended` and contradicts minimality of 2q.

The orbit check in [check.py](check.py) also checks the extended
transfer and the least-denominator bound for n = 2 and n = 3.

### Reaching six times the block count

For n ≥ 2, `least_coprime_six` proves that a least cover below 6N
is coprime to ten. This implies the earlier 2393N/400 bound for n ≥ 3.
By the previous results we need only exclude k = 2q with 29N < 10q
and q < 3N. Equality at the lower endpoint is impossible since q is
odd and 100 divides N. The order is at least N−1 so the index is at
most three. Index three is handled by `remove_two_three`.

At index two suppose q fails to cover. Then −1 is a power of ten
modulo q by reflection, so 3 cannot divide q. Use the same labels
as above. For z = 1, 2 choose the block numbered z⌊N/3⌋+1. If its
remainder is r, put s = 3r−zq. Since N ≡ 1 mod 3 we get

    (3−z)q ≤ Ns < (6−z)q.

Thus 9 ≤ s+3z < 18 and s ≡ −zq mod 3. The required label of s
is opposite to that of 3. Here are all the choices.

| z | q ≡ 1 mod 3 | q ≡ 2 mod 3 |
|---|---|---|
| 1 | 8, 11, 14 | 7, 10, 13 |
| 2 | 4, 7, 10 | 5, 8, 11 |

Five ordinary windows complete the proof. Write C(p) as p's label.

| t | b | y | Possible s | Consequence |
|---|---|---|---|---|
| 1 | 3 | 0 | 9, 10, 11 | C(11) = 1 |
| 5 | 2 | 4 | 34, 39, 44 | C(17) = 1 or C(3) = C(13) |
| 2 | 2 | 1 | 13, 15, 17 | C(13) = 0 or C(3) = 1 or C(17) = 0 |
| 2 | 4 | 0 | 24, 26, 28 | C(3) = 1 or C(13) = 1 or C(7) = 0 |
| 5 | 0 | 2 | 2, 7, 12 | C(7) = 0 or C(3) = 0 |

For q ≡ 1 the two thirds force C(7) = 1, hence C(3) = 0
and C(13) = 1. For q ≡ 2 the second third forces C(3) = 0,
then the first third forces C(7) = 1 or C(13) = 1. Either way
C(13) = 1 by the fourth ordinary window. The second and third
ordinary windows now give opposite labels for 17.

This leaves the coprime candidates and the range from 6N open.

### Quadratic windows through 7.92N

For n ≥ 3, `ShortCover.least_coprime_792` in [Bound.lean](Bound.lean)
proves that a least cover k satisfying 100k < 792N is coprime to ten.
Lean checks the entire argument, including all 18 interval cases.
The [648 windows](windows.json) were found by a Z3 search.
Replaying the proof requires no solver.

Suppose a least cover in the new range shares a factor with ten.
As above k = 2q, with q coprime to ten, 3N < q < 3.96N and order
at least N−1. The endpoint 3N is even. Index four or higher would
force q ≥ 4(N−1) > 3.96N. Index three is excluded by
`remove_two_three`. At index two, reflection gives 3 ∤ q, and
2 and 5 both have label one since otherwise q itself covers.

Each case specifies the residue e of q modulo 3 and an interval
LN < 100q < KN. No internal endpoint can give equality since
1000 divides N and 10 does not divide q. Each row gives t, b, y with
t dividing 3000. Thus t is a unit modulo q. Choose z in [0,t)
with zq ≡ −y modulo t. For a = ⌊zN/t⌋+b the offset is

    u = ta − zN = tb − h,     h = (−1000ye) mod t.

Indeed N ≡ 1000 modulo 3000 and qe ≡ 1 modulo 3. The row checks
ensure 0 < a < N and u ≥ 0. By `decimal_window`, coverage gives
a remainder r from the shifted orbit and s = tr−zq with

    Lu < 100s < K(u+t),     s ≡ y modulo t.

The chosen s is a unit and has label opposite to t. Extend the
label assignment to all primes by assigning arbitrary bits to primes
dividing q. This can only add choices. The [generator](generate_windows.py) factors the
candidate integers and supplies a parity decision tree. A factor
list encodes the XOR of its labels, with multiplicities. Every row
requires at least one candidate whose XOR differs from that of t.

[Rows.lean](Rows.lean) checks that the lists include every possible
s from [the window bounds](Windows.lean). A possible s is below
4t(b+1) ≤ 4000, so its label uses only bits through position 4000.
The factor lemma uses only the product of a list, without requiring
a primality oracle. Extra choices can only weaken a row.

[Parity.lean](Parity.lean) proves that a substitution preserves the
XOR value under any satisfying assignment. The checker either splits
on both values of an expression or verifies that a row forces a value.
Each branch must reach a row with every expression false.
[Certificates.lean](Certificates.lean) checks the generated hints by
kernel reduction. Both final theorems use only `propext`,
`Classical.choice` and `Quot.sound`.

With Lean 4.33.1 on PATH and matching Mathlib on LEAN_PATH, run
`bash problems/a205989/check-windows.sh` from the repository root.
It checks reproducibility of the generated file and rebuilds all
six modules in a temporary directory. For a separate arithmetic check
run `scripts/capped.sh python3 problems/a205989/windows.py`.
Coprime candidates and the range from 7.92N onwards remain open.

## At most four distinct primes

For n ≥ 2 and N = 10ⁿ, every covering denominator k below 14N has
at most four distinct prime factors. This includes every denominator
strictly below the covering power of seven used in H2. That power itself
has just one prime factor.

Write d = gcd(k, 10000), q = k/d. For a cover in this range,
`decimal_split` and `shifted_criterion` give gcd(q,10) = 1,
d in {1,2,4,5,8,10} and dm ≤ 14, where m is the index of the powers
of ten in the units modulo q. The new `support_cases` theorem in
[ShortCover.lean](ShortCover.lean) gives exactly two possibilities
when k has four distinct prime factors.

| d | q | m | Order of 10 modulo q |
|---|---|---|---|
| 1 | k | 8 | φ(q)/8 |
| 2 | k/2 | 4 | φ(q)/4 |

To see why, let ω count distinct prime factors. For every q coprime
to ten there is a positive even period t with $2^{ω(q)}t\mid2φ(q)$.
For q = 1 take t = 2. For an odd prime power take its totient.
On combining coprime components take the lcm of their periods.
The gcd is even, giving the extra factor of two needed for induction.
Since the order divides t, cancelling it gives $2^{ω(q)}\mid2m$.

Consequently $2^{ω(k)}≤2^{ω(d)}2m≤2dm≤28$. Four factors require
$2^{ω(d)}2m≥16$. Testing the six values of d leaves 1 and 2, and
the divisibility condition then forces the two indices in the table.
These are necessary conditions. Excluding the surviving denominators
before the first candidate prime remains open.

## Wilson for lengths 1 through 100

[WilsonRange.wilson](Range.lean) proves that for each integer $1≤n≤100$
there exists a prime p that is simultaneously the least candidate and
the least positive denominator whose reciprocal contains every block
of n digits. The theorem uses the original definitions of `Cands` and
`AllBlocks`. It includes existence of p in this range.

For $2≤n≤100$ the proof exhibits a candidate q with $2q≤3·10^n$.
The least candidate p is then at most q. If a smaller positive
denominator covered all blocks, the [long division theorem](../../proofs/oeis-a205989.R1.H1.lean)
and `candidate_of_small` in [R1](../../reductions/oeis-a205989.R1.lean)
would make it a candidate too. The witness q need not be minimal.
For example at length two the certificate uses 113.
At length one, 17 works as an upper bound. The extra denominators
15 and 16 cannot give digit 9, since that would require remainder
14 or 15 respectively, incompatible with powers of ten.

Each certificate factors $q-1$ and checks $10^{q-1}≡1$ modulo q
and $10^{(q-1)/r}≢1$ for every prime r dividing $q-1$.
Lucas's criterion proves primality and the order test proves that
10 generates the units. Lean checks the modular exponentiation by
repeated squaring and verifies the entire factor list. No assumption
about prime gaps or the correctness of the Python search is needed.

From the repository root with the prebuilt toolchain, run
`bash problems/a205989/check-range.sh`. The script rebuilds the
upstream statement, R1, the long division proof and the range theorem.
To regenerate the certificates run `python3 problems/a205989/witnesses.py`.
The range proof gives no upper bound for the first candidate beyond
length 100. The general submission still needs that case.

## Staged reduction to finite residue tests

On December 27 the [merged split by length](https://github.com/lefttosolve2/open-math-agents/blob/4ba9a57b416f8578c87f9cd941e2fcd6855090c2/reductions/oeis-a205989.R1.H2.R1.lean)
took the path of our second reduction. The local candidate-bound route
and the two finite tests below refer to the earlier hypotheses. See
[the archive](../../PLAN-finished.md#december-27-a205989-prerequisite-change)
before adapting any of these proofs.

The [finite search reduction](../../reductions/oeis-a205989.R1.H2.R1.H2.R1.lean)
depends on the [second reduction](../../reductions/oeis-a205989.R1.H2.R1.lean).
If any positive denominator below the first candidate covers all blocks,
choose the least such denominator k. A cover with 2k < 3N would itself
be a candidate by R1, so minimality preserves the lower bound on k.
The upper bound follows from the original counterexample and the
power-of-seven estimate.

* [H1](../../proofs/oeis-a205989.R1.H2.R1.H2.R1.H1.lean) supplies a candidate
  with 2p ≤ 3N for every length from 2 to 100. This contradicts k < p.
* [H2](../../proofs/oeis-a205989.R1.H2.R1.H2.R1.H2.lean) limits the least
  cover to at most four distinct prime factors. Below 2N it is a
  prime power with maximal order. Below 7.92N it is coprime to ten.
  Otherwise it can also be twice a denominator coprime to ten.
  For each block the shifted criterion tests four initial positions
  and at most fourteen candidate remainders.
* H3 remains open. For lengths above 100 it must exclude denominators
  passing all these tests below both the first candidate and the
  power-of-seven bound. The search is finite for fixed n and p.
  There is no uniform bound on n.

The separate prime-gap obligation R1.H2.R1.H1 is also open.

## Restricting higher powers below twice the block count

Here is a non-effective consequence of the short-cover criterion, separate
from the Lean checks. Fix B ≥ 2. Only finitely many lengths can admit a
covering k = q^a below 2N with q prime, a ≥ 3 and some divisor b of a
in [2,B]. This includes **all even exponents at least four** at once.

Fix b and write n = bm+r, 0 ≤ r < b. Set T = 10^m, x = q^(a/b)
and α = (2·10^r)^(1/b). This is an algebraic irrational because the
valuations r+1 and r at 2 and 5 cannot both be divisible by b. By
the spacing condition,

    0 < (αT)^b − x^b < q = x^(b/a).

Factor the difference of powers and bound the other factor below by
(αT)^(b−1). Since x < αT and a ≥ 3,

    0 < α − x/T < α^(1−b+b/a) T^(−b+b/a) ≤ T^(−4/3).

The fraction is reduced since q is coprime to 10. Its denominator
has only primes 2 and 5. [Ridout's theorem](https://mathworld.wolfram.com/RidoutsTheorem.html)
with ε = 1/3 therefore leaves only finitely many such fractions for
each b,r. A reduced denominator determines m. There are finitely many
pairs b,r, proving the claim.

This gives no computable cutoff at 100. For squares the exponent in
the estimate is only one. Higher powers with least exponent factor
tending to infinity, denominators at least 2N and the prime-gap
obligation also remain outside the argument.

## Mixed powers lower the universal cover bound to 8.8N

For n > 100, some denominator below 44N/5 covers all blocks,
independently of any hypothesis on primes with primitive root 10.
[MixedCover.lean](MixedCover.lean) proves this directly for N ≥ 10¹⁰¹.
Run `scripts/capped.sh python3 problems/a205989/mixed_cover.py` for the two exact finite
checks. For shorter lengths the existing Lean certificates suffice.

Put K = 7ᵃ23ᵇ with a,b positive. The orbit of 10 modulo 161 has
length 66 and maximum cyclic gap 8. Neither prime square divides
10⁶⁶−1. By lifting the exponent, the least positive j with
K dividing 10^(66j)−1 is 7^(a−1)23^(b−1). Thus the orbit modulo K
has exactly as many elements as the full inverse image of the orbit
modulo 161. Equality follows by containment, so the gap stays 8.
If K > 8N every interval [iK/N,(i+1)K/N) contains an orbit point.

Normalize 23ᵇ for 1 ≤ b ≤ 50 into [1,7) by division by powers of
seven. The consecutive ratios, including the wrap to seven times
the smallest value, are all below 11/10. The next member of the
periodically scaled list strictly above 8N therefore lies below
44N/5. Its exponent of seven is positive since 7·23⁵⁰ < 8N.

## Eliminating four distinct primes from the least cover

The following argument is on paper. Use the existing support theorem
above for a least cover k at n > 100. If k has four distinct prime
factors, either k = q is odd with four primes and index eight, or
k = 2q with q odd with three primes and index four. In either case
q is coprime to ten. Write H for the powers of 10 modulo q. The
positive blocks require at least N−1 elements in H (in the even case
the remainders after the initial one are twice the elements of 5H).
Thus φ(q)/q ≥ 10(N−1)/(11N). In particular all prime divisors of q
are at least 13. A factor 11 would leave another prime ≤ q/11 < N,
putting the product strictly below the lower bound. At most one
prime is below 23, since even
(16/17)(18/19) < 10(N−1)/(11N).

We construct a run of L consecutive residues missing the required
coset cH, with (L,c) = (18,1) or (9,5), respectively. Choose one
prime divisor at which 10 is a nonsquare if possible, otherwise any
one. Reserve another prime P ≥ 23 for last. Choose the starting
residue t at the first prime so that the middle position t+⌊L/2⌋
is zero. Every surviving position now has at most one possible
parity of the exponent in c·10^j, or both parities give identical
quadratic characters at every prime.

At each intermediate prime choose t independently. Each surviving
position matches the required nonzero quadratic character for strictly
less than half of all choices. Thus some choice reduces 17 positions
to at most 8 and then at most 3, or 8 directly to at most 3 in the
even case. The Chinese remainder theorem combines all choices.

For the last prime, let i run over the remaining positions and let
εᵢ be their required signs. Sum ∏ᵢ(1−εᵢχ(t+i)) over t modulo P,
where χ is the quadratic character, including χ(0)=0. A positive
product eliminates every remaining position. The linear sums vanish,
each pair sum is −1 (substitute the ratio of the two linear factors),
and the three-factor sum has absolute value at most 2√P by
[Hasse's bound](https://math.mit.edu/classes/18.783/2019/LectureNotes8.pdf)
on the elliptic curve with these three distinct roots. The sum is
at least P−3−2√P > 8. Each term is at most 8, giving at least two
choices. Avoid t ≡ −⌊L/2⌋ modulo P.

Take the representative in [0,q). The run cannot contain 0 modulo q,
since the only possible position for it at the first prime is the
middle one, which was excluded at P. Thus t > 0 and t+L ≤ q.
With W = q/N, the interval for block ⌈t/W⌉ lies in [t,t+L)
because 2W < L. This positive block is missing, a contradiction.

It follows that the least cover has at most **three** distinct prime
factors. The argument does not bound the first candidate prime or
eliminate the remaining smaller covers.

## A restriction on three distinct primes

Here is a paper consequence of the 8.8N bound. If a least cover for
n > 100 has three distinct prime factors, **its second largest prime
is at most 610000**. In fact, any prime above this bound must be the
only odd prime factor at which 10 is a nonsquare.

The earlier decimal split gives k = q or 2q, with q coprime to ten.
Again take (L,c) = (18,1) or (9,5). In the even case the first
remainder contributes only block zero and the later remainders
are twice elements of 5H. Suppose P > 610000 divides q, with
10 square at P or nonsquare at some other prime dividing q.

Choose a first prime other than P where 10 is a nonsquare if
possible, otherwise any other prime dividing q. Make the middle
offset zero there. This fixes the parity of the exponent at each
surviving position whenever any character depends on parity.
For k even at most eight positions remain. For k odd the third
prime reduces at most 17 survivors to at most eight by averaging
as above. Thus at P there are s ≤ 8 positions i with prescribed
nonzero signs εᵢ. Write χ for its quadratic character.

Sum ∏ᵢ(1−εᵢχ(t+i)) over t modulo P. For each nonempty subset of
size j, the polynomial in its character sum has j distinct linear
factors since P > L. By the [multiplicative Weil bound, Theorem 5](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35)
its absolute sum is at most (j−1)√P. The full sum is therefore at least

    P − √P ∑_{j=1}^8 binom(8,j)(j−1) = P − 769√P > 18·256.

Each term is between zero and 256, so choose a positive term avoiding
all L residues −i, 0 ≤ i < L. CRT gives a run missing the coset and
avoiding wraparound. Since 2q/N < L, the positive block argument above
contradicts coverage. Only a sole nonsquare prime can escape this
argument, so two primes above the bound are impossible. Exponents are
unrestricted and a single large prime remains possible.

## Why the prime gap still matters

[MixedCover.lean](MixedCover.lean) proves `necessary` and `decades`
directly from the outstanding R1.H2 statement. A single candidate
at or above 10ᵐ forces **distinct** candidates in [10ⁿ,8.8·10ⁿ)
for every 101 ≤ n ≤ m if R1.H2 holds. This uses the short-cover
criterion and the constructed denominator, without assuming infinitely
many candidates. Thus a proof by denominator structure alone would
still imply a prime distribution theorem. A missing interval and a
single later candidate would refute R1.H2. The implication gives no
uniform proof that the intervals contain candidates.
