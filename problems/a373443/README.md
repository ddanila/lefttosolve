# A373443 practical numbers plus hexagonal numbers

## Small square divisors of the discriminant

[OEIS A373443](https://oeis.org/A373443) asks whether 1332329 is the largest exception to representation as a practical number plus a hexagonal number. See [Somu and Tran, Table 1](https://cs.uwaterloo.ca/journals/JIS/VOL27/Somu/somu5.pdf). The [merged singular branch](https://github.com/lefttosolve2/open-math-agents/pull/169062) uses the jump from 3 to 9.

[Our reduction](../../reductions/oeis-a373443.R1.H2.R1.H1.R1.lean) gives a sufficient condition for every positive n. Write D = 8n + 1. If an odd b ≥ 3 satisfies b² ∣ D and 2b⁴ ≤ n, then n has the required representation. The argument allows composite b.

Choose the largest power of two u with 2(ub)² ≤ n. Then n < 8(ub)² and b < 2u. Combining the binary root with 4k ≡ 1 modulo b by CRT gives k < ub. Since 8H(k)+1 = (4k−1)² for positive k, the positive remainder n−H(k) is divisible by ub². Starting from the practical number u, both multiplications by b preserve practicality. The remaining quotient is less than ub² because b² ≥ 9, so one last multiplication works.

This includes infinitely many inputs on the unresolved branch. For example n ≡ 128 (mod 225) gives D ≡ 0 (mod 25) and D ≡ 8 (mod 9), so b = 5 works from n ≥ 1250.

The remaining cases both require D to be a nonsquare modulo 9. Either D is squarefree, or every squared prime divisor p² has n < 2p⁴ and D = p²r with r < 16p². The proof does not give a short root when the discriminant has no small square divisor.

## Counting exceptions

The exact R1.H2.R1 parent separates the exceptions for which
8n+1 is a nonsquare modulo 9. The following argument applies
to all residues and bounds the number of exceptions.

Let m be the largest power of two with `2m²≤n`, for n≥2.
Then `2m²≤n<8m²`. The polynomial `H(k)=k(2k−1)`
permutes the residues modulo m. Indeed
`H(k)−H(l)=(k−l)(2(k+l)−1)` and the second factor is
odd. Choose the unique k in `[0,m−1]` with `H(k)≡n`
modulo m. Since `H(k)<2m²≤n`, write
`n−H(k)=m u` with `1 ≤ u < 8m`.

The power of two m is practical and has divisor sum
`2m−1`. The multiplier lemma in the upstream parent
shows that multiplying a practical number d by any
positive integer at most `σ(d)+1` preserves practicality.
Thus if all prime factors of u are at most 2m, multiply
them in one at a time, using `σ(d)≥σ(m)` at each step.
If u is even, use the practical base 2m and the single
multiplier `u/2<4m=σ(2m)+1`. Consequently a failure
requires u odd with a prime factor p>2m. The quotient
u/p is odd and strictly less than 4, so u is either p
or 3p.

For each fixed m the map `n ↦ (k,u)` is injective.
There are at most m choices of k and at most
`π(8m)+π(8m/3)` exceptional quotients. The elementary
prime-counting bound `π(x)=O(x/log x)` bounds the
exception count in this shell by `O(m²/log m)`.
Summing over powers of two with `2m²≤X` gives
`O(X/log X)` possible exceptions up to X. In particular
the represented integers have natural density one.
The remaining leaf `R1.H2.R1.H1` requires excluding
exceptions above 1332329 with `8n+1` nonsquare modulo 9.
The upstream proof at `R1.H1` establishes that 1332329
itself is exceptional. The upstream proof at `R1.H2.R1.H2`
handles squares modulo 9 that fail to lift to 243, and
the parent reduction handles squares modulo 243.

There is one further restriction in a shell with m even.
If `H(k+m)<n`, the quotient at that next root is
`u−(4k+2m−1)`. For an odd u this is a positive even
integer below 8m, and the same argument with base 2m
gives a representation. Any exception therefore has
`n≤H(k+m)`, and hence `u≤4k+2m−1<6m`. This rules
out `u=3p` with `p>2m`, leaving only `u=p`.

## A second power-of-two scale

For `m≥2` put `h=m/2`. The other index in `[0,m−1]`
congruent to k modulo h is `k′=k+εh`, where `ε=1`
if `k<h` and `ε=−1` otherwise. Its residual is
`n−H(k′)=hv`, with

```
v = 2u − ε(4k+2εh−1).
```

Here v is odd and `0<v<16m`, since `0≤H(k′)<2m²≤n`.
For an exception, v must have a prime factor `p′>2h=m`,
by the same practical multiplier argument at base h.
Thus `v=cp′` for an odd `c<16`. At fixed m, ε and c,
the pair of primes `(p,p′)` determines u and v, then k
by the displayed equation, and finally n. The shell
therefore has at most `16π(6m)π(16m)` exceptions,
which is `O(m²/(log m)²)`.

Summing over the powers of two gives
`O(X/(log X)²)` exceptions up to X. The shells with
`m≤X^(1/4)` contribute `O(X^(1/2))` by their sizes,
and the larger shells have `log m≥(log X)/4` and
`Σm²=O(X)`.

For an exact cutoff, one route is to use more hexagonal
indices congruent to k at smaller powers of two and force
at least one residual to be practical. Counting simultaneous
prime conditions leaves open whether any exceptions persist
above the required cutoff.

## Any fixed number of scales

For every fixed integer `t≥1`, the number of exceptions
up to X is `O_t(X/(log X)^t)`. To see this, work in a
shell with `m≥2^t`. For `1≤j<t`, put `h_j=m/2^j`
and toggle the bit of k corresponding to `h_j`. This
gives `k_j=k+ε_j h_j` in `[0,m−1]`, with `ε_j=±1`.
The positive quotient at scale `h_j` is

```
v_j = (n−H(k_j))/h_j = 2^j u − ε_j(4k+2ε_j h_j−1).
```

It is odd and less than `8·2^j m`. The multiplier
argument forces an exception to have `v_j=c_j p_j`,
where `p_j>2h_j` is prime and `c_j<2^(2j+2)` is odd.
At scale m we already have the prime `u>2m`.

Fix the signs and cofactors. Restrict `(u,k)` to each
residue pair modulo the least common multiple of the
cofactors (use 1 if there are none). Discard pairs where
the corresponding `c_j` fails to divide `v_j`. On each
remaining pair, reparametrizing by integer coordinates
makes `u` and `v_j/c_j` integral affine-linear forms.
Their linear parts have pairwise distinct directions,
since the signed slopes are determined by the distinct
signed powers `ε_j 2^j`, with the direction of u separate.
The coefficients of the linear parts depend only on t
and the fixed residue data, and the constant terms are
`O_t(m)`.

Apply the upper-bound sieve from Theorem D.3 of Green
and Tao's [Linear equations in primes](https://arxiv.org/pdf/math/0606088#page=67)
to these forms in a box of side `O_t(m)`. All the prime
values being counted exceed `2m/2^(t−1)`, so the
squared truncated divisor sum with support at a small
fixed power of m contributes one factor of order `log m`
per prime value. The exceptional primes in the sieve
divide the nonzero determinants of pairs of linear parts,
so belong to a fixed finite set. For the other primes,
the zero sets are distinct lines, and the local factor
is `1+O_t(1/p²)` because each line has density `1/p`
and each pair meets in one point. The product of local
factors is therefore bounded uniformly in m, including
the finitely many exceptional primes. The theorem gives
`O_t(m²)` for the weighted sum and thus
`O_t(m²/(log m)^t)` candidate exceptions in the shell.
There are only `O_t(1)` choices of signs, cofactors and
residue pairs. The same split at `m=X^(1/4)` used for
two scales now gives the claimed bound for any fixed t.

## Eventual coverage from one odd prime

Fix an odd prime q. Every sufficiently large n for which
`8n+1` is a nonzero square modulo q has a representation.
The threshold here may depend on q.

Choose a real `δ` with `0<δ<2/(q−1)`. For sufficiently
large a and b, `d=2^b q^a` is practical and
`σ(d)≥(2+δ)d`. Indeed, start with the practical base
`2^b` with `q≤2^(b+1)` and multiply by q repeatedly.
The divisor sum ratio is
`(2−2^(−b))(1+1/q+⋯+1/q^a)`, which tends to `2q/(q−1)`
as both exponents grow.

For all sufficiently large n we can choose such a and b with
`sqrt(n/(2+δ))≤d≤sqrt(n/2)`. To see this, take logarithms
to base 2. The resulting interval for `b+a log₂(q)` has
fixed positive length. Since `log₂(q)` is irrational,
a finite set of exponents a above any prescribed lower
bound has fractional parts dense enough to hit every
interval of that length modulo 1. Choose one of these a
and translate by an integer b. As the interval moves to
the right, b eventually exceeds its prescribed lower bound.

The square root of `8n+1` lifts from q to `q^a`, since
the derivative of the square at a nonzero root is invertible
modulo q. Thus `(4k−1)^2=8H(k)+1` gives a root of
`H(k)≡n` modulo `q^a`. Combine it with the unique root
modulo `2^b` and take `0≤k<d`. Then `H(k)<2d²≤n` and
`(n−H(k))/d≤n/d≤(2+δ)d≤σ(d)`, so the multiplier lemma
makes the positive residual practical.

This gives eventual coverage on full residue classes and
a necessary condition on any unbounded sequence of
exceptions. For each fixed finite set of odd primes, once
n is sufficiently large, an exception must avoid being a
nonzero square at every prime in that set. To reach the
exact cutoff by this route requires uniform control of a
suitable modulus and its size as n varies.

## Explicit coverage by overlapping intervals

Suppose a practical modulus d has at least r distinct roots
of `H(k)≡n (mod d)` in `[0,d−1]) that agree modulo s,
where s divides d. The smallest is less than
`M=d−(r−1)s`. Therefore every n in
`[2M²,d(σ(d)+1)]` with these root conditions has a
representation by the multiplier lemma.

In the tables below, d is a power of two times an odd
part. When the discriminant is a nonzero square at an
odd prime dividing d, there are two distinct roots
modulo its full power in d. Each such prime doubles the
number of roots by the Chinese remainder theorem. Take
the same root modulo the power of two and, when 3
divides d, the same root modulo 3.

Doubling d and s doubles M and preserves these root
conditions. The ratio `(σ(d)+1)/d` is nondecreasing
under doubling: for `d=2^b o` with o odd, it is
`2σ(o)/o − (σ(o)−1)/d`. Hence an interval in either
table dilated by a factor of four is still covered.
In each table, the intervals overlap, start below
1332330, and reach beyond `4·1332330`. Repeated
dilation proves coverage throughout the range of the
exact leaf for the indicated classes.

For `n≡4 or 7 (mod 9)` and `n≡0 or 1 (mod 5)`,
take `s=3·2^b` and `r=2`. Here `k=1` is a root
modulo 3 and the discriminant is a nonzero square
modulo 5. The first interval can start at 1175812
using the sharper endpoint `H(M−1)+1`.

| d | Factorization | M | 2M² | d(σ(d)+1) |
| ---: | :--- | ---: | ---: | ---: |
| 960 | 2⁶·3·5 | 768 | 1179648 | 2927040 |
| 1200 | 2⁴·3·5² | 1152 | 2654208 | 4614000 |
| 1500 | 2²·3·5³ | 1488 | 4428288 | 6553500 |

If `8n+1` is a nonzero square modulo each of 5, 7,
and 11, take `s=2^b` and let r be 2 or 4 according
to the number of odd primes used. This second
table applies independently of n modulo 9. In
particular, it covers 150 classes modulo 3465 in
the nonsquare-modulo-9 branch: there are five choices
modulo 9 and respectively two, three, and five
choices modulo 5, 7, and 11.

| d | Factorization | M | 2M² | d(σ(d)+1) |
| ---: | :--- | ---: | ---: | ---: |
| 896 | 2⁷·7 | 768 | 1179648 | 1828736 |
| 880 | 2⁴·5·11 | 832 | 1384448 | 1965040 |
| 980 | 2²·5·7² | 968 | 1874048 | 2347100 |
| 1280 | 2⁸·5 | 1024 | 2097152 | 3925760 |
| 1400 | 2³·5²·7 | 1376 | 3786752 | 5209400 |
| 1792 | 2⁸·7 | 1536 | 4718592 | 7327488 |

All listed moduli are practical by adjoining their odd
prime factors in increasing order, with multiplicity,
using the multiplier lemma. For example, at d=980 the
base 4 admits the factor 5, and `σ(20)+1=43` admits
7 twice.

There is a limitation to a fixed finite collection of odd
primes: choose `n≡2 (mod 9)` and choose `8n+1` to be a
nonzero nonsquare at each other prime in the collection.
The Chinese remainder theorem gives arbitrarily large
such n. At these n no modulus using one of those odd
primes can supply a hexagonal root. Coverage of the
remaining classes needs moduli with other primes or
a separate treatment using powers of two.

The multiplier argument uses
`OMA.R_oeis_a373443_R1_H2_R1.A373443Bridge.pracMul`
and `twoPrac` in the exact upstream parent.

## Seven shifts modulo 5

The [checked reduction](../../reductions/oeis-a373443.R1.H2.R1.H1.R1.H1.R1.lean) for the squarefree branch uses a different argument from the interval tables above. Its main shift lemma works without assuming squarefreeness. Set H(k) = k(2k−1) and choose a power of two v with 32v² ≤ n < 128v². Assume v ≥ 5.

Take the binary root x below 8v. If H(x) < n, the practical base 8v works. Otherwise 4v ≤ x < 8v. When D = 8n+1 is a nonzero square modulo 5, there are two usable residue classes of shifts i for which H(x−iv) ≡ n modulo 5. Even shifts give the base 10v and odd shifts give 5v. For the latter, bounding the gap from the preceding root by 55v² suffices.

* If D ≡ 4v² modulo 5, shifts 1 through 7 cover every possibility.
* If D ≡ v² modulo 5, a surviving exception has 6v < x < 8v, 4x ≡ v+1 modulo 5, and H(x) ≡ n modulo 40v. At shift three, n−H(x−3v) = 5vq with 11v < q ≤ 16v. If q were composite, each of two nontrivial factors would be at most 8v. Multiplying 5v by them successively would give a practical number. Thus q must be prime.

The other residual has n modulo 5 in {2,3,4}. The reduction was checked with the exact merged [parent PR #295462](https://github.com/lefttosolve2/open-math-agents/pull/295462). The remaining four residues modulo 7 still need a proof.

### Prime quotient closed locally

The [H2 proof](../../proofs/oeis-a373443.R1.H2.R1.H1.R1.H1.R1.H2.lean) passed upstream lint and the stock kernel checker with both pending ancestors staged. File it only after the modulo 5 reduction lands. The proof covers arbitrarily large inputs.

For n above the target, v = 2^a has a ≥ 7. The shift polynomial

    G(r) = (3−r)(4x−1−2v(3+r)) − 5q

satisfies H(x−vr)−n = vG(r) over the integers. Its roots 0 and 3 modulo 5 have nonzero derivative modulo 5, so each lifts to every power of 5. The proof tracks all five possible next digits at each fork.

Write v = VM with M a power of two and LM ≤ x < UM. Start with H(x) ≥ n. From H(x−yM) ≥ n, move to a shift z between y and L. Choose a power of two w ≥ 4 dividing V and z, and a power d of 5 with z ≡ Vr modulo d for a known root r. Then m = wMd divides n−H(x−zM). It is practical. The certificate checks

    (z−y)(4U−2(z+y)) ≤ wd((2w−1)(5d−1)/4 + 1).

Multiplying by M² bounds the drop in H by m(σ(m)+1). A positive residual would therefore be practical, contradicting membership in S. This propagates H ≥ n up to z ≥ 3V, where the positive quotient forces H < n.

Below x/v = 7.5 two shifts suffice. Above that threshold, split at 7.75. For V = 2^41 the trees exclude every lift of 3 in both bands, covering all a ≥ 41. For 7 ≤ a ≤ 40 the surviving pairs r,s determine 4x and 5q modulo the final power of 5 by subtracting the root equations and cancelling s−r. The finite check leaves 96 pairs after the original bound and congruence. Explicit divisors exclude 77 and practical representations exclude 19.

Run `scripts/capped.sh python3 problems/a373443/prime_quotient.py` from the repository root to reproduce and compare all 70 certificate blocks. Add `--emit` to print them. The generator is outside the trusted proof. Lean verifies the chains, exhaustive branching, finite scans and witnesses.

### A pair of prime quotients modulo seven

The [next reduction](../../reductions/oeis-a373443.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean) treats the squarefree residual after the modulo 5 argument. The new estimate itself works without assuming squarefreeness.

For n above the target choose the unique power of two w with 128w² ≤ n < 512w². Suppose n modulo 7 is 0, 1 or 3, precisely the classes where 8n+1 is a nonzero square modulo 7. **Every exception then has n < 288w² and 8n+1 ≡ 16w² modulo 7.** This rules out two of the three classes at each scale and all three throughout the interval from 288w² to 512w² exclusive. This uniform exclusion is the independent reason for the reduction.

Take the binary root x below 16w. If H(x) < n, the power of two already gives a representation. Combine x modulo 2w with the two roots modulo 7 to obtain y < z < 14w. The larger root is at least 2w. If x exceeds z by at most 10w, the drop in H is at most 440w², covered by the practical modulus 14w. A larger difference must equal 12w, permitting modulus 28w. Hence n ≤ H(z), and the same 14w bound yields n ≤ H(y).

Now y > 8w. The two roots differ by 2w or 4w. In the latter case z−7w = y−3w gives a representation with modulus 7w. In the former, put k = y−7w. This gives w < k < 5w and

    n = H(k) + 7wp = H(k+2w) + 7wq
    15w < q < p ≤ 34w
    7q + 8k + 8w = 7p + 2.

Both quotients must be prime. A smaller quotient works by practical closure, and a composite quotient can be multiplied in two stages. The difference identity forces the discriminant residue above.

H1 retains the four other residue classes. H2 asks to eliminate the prime pairs. The first attempt to lift roots over broad intervals left growing lists. Narrower intervals give the cutoffs below.

### Seven-adic cutoffs

The [finite reduction](../../reductions/oeis-a373443.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean) and [small child](../../proofs/oeis-a373443.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.lean) passed upstream lint and the stock checker with the pending ancestors staged. These files depend on the modulo 7 reduction above.

Put V = 2w, x = k+7w and t = (H(x)−n)/V. Then

    H(x−Vr)−n = V G(r),    G(r) = t + r(2Vr−4x+1).

The difference of the prime quotients gives 4x+2V ≡ 1 modulo 7. As t is divisible by 7, the two simple roots are 0 and 6. Split 4 ≤ x/V < 6 into sixteen intervals of width 1/8. For each interval, one of these roots has an exhaustive tree of lifts ending in practical contradictions. The cuts propagate H ≥ n to an index below 4V, impossible since n ≥ 32V². Scaling the shifts by any power of two preserves each cut. The largest starting V is 2^45, so w = 2^a must satisfy a < 44. Most intervals have much smaller cutoffs. The upper bound n < 288w² eliminates a ≤ 6.

For the surviving scales lift both roots to r,s modulo P, a power of seven. Subtract the equations and cancel the unit r−s to get 4x ≡ 1+2V(r+s). Substitution gives t ≡ 2Vrs. These determine two short arithmetic progressions. The lower bounds on n and q truncate the t progression. For a from 7 to 12 the kernel verifies all 96 combinations of interval and scale, including explicit divisors or practical representations. The exceptional witness at n = 10190519 uses H(2239) + 4·7·19·313.

Run `scripts/capped.sh python3 problems/a373443/seven.py` from the repository root. It compares all 112 generated certificates with the Lean data, then checks the entire finite range independently. It combines shifts from both root lists before scanning each pair. The mod 9 condition excludes n divisible by 3 or congruent to 1 modulo 9. After this and the mod 5 and small prime filters, 38,266 cases have an explicit divisor and 10,039 have a practical representation. These counts include both finite children.

### Larger finite certificate

For 13 ≤ a < 44 the interval cutoffs leave 131 combinations. The [Lean proof](../../proofs/oeis-a373443.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.lean) shares 337 distinct lists across 95,122 cuts. A code (j,i,s,t) selects a root R from the current lift, 0 or 6. With m = (V/2^j)·7^i the shift is (VR mod m) + tm. Lean checks the decoded cuts and derives the surviving roots directly from the trees.

There is no table of witnesses. First try gcd with 128! and the divisor 149 on each prime candidate. For each remaining point try j from 1 to 64, set u = V/2^⌊log₂ j⌋ and z = x−ju. Take d = gcd(⌊(n−H(z))/u⌋,128!). The checker verifies the exact equality n = H(z)+ude and the bounds 0 < d ≤ 2u and 0 < e ≤ ud, which suffice for practicality. The independent Python check above prunes pairs more aggressively, so its counts differ.

Run `scripts/capped.sh python3 problems/a373443/large.py > /tmp/SevenCodes.lean` to regenerate the block from `namespace SevenCodes` through `end SevenCodes`. The depths and batch sizes affect runtime only. Checking the largest band (V = 2^35, interval 47) in one declaration with `scripts/capped.sh lean -j3 .oma/pass185/hard.lean` reached a 7 GiB peak and was killed. Separate kernel decisions now cover consecutive rows of the Cartesian product. The proof joins them and checks that they cover the full list.

The first full runs of `scripts/capped.sh bash tools/check.sh "$file" "$result"` with three threads and with one thread both reached 7 GiB and were killed. The declarations alone used about 1.4 GiB. Set `MIMALLOC_PURGE_DELAY=0` for the checker so that freed pages are returned immediately. This leaves the memory limit and kernel checks unchanged. The stock checker accepted the 321,860-byte proof in 9 min 18 s at a 2.9 GiB peak with the pending ancestors staged on 905987af97. Check the upstream CI result when filing, as the remote allocator settings may differ.

## Large square cofactors

[LargeSquare.lean](LargeSquare.lean) proves an equivalent form of the pending large-square H2 against parent blob `0913343075`. Write 8n+1 = p²r with p prime. The parent gives r < 16p² and n < 2q⁴ whenever q² divides 8n+1. Every cofactor left after dividing by an odd square is 1 modulo 8 and a nonsquare modulo 9. It is at least 17, since 1 and 9 are squares. If q² divides r, write r = q²s. Then s ≥ 17 forces q < p, contradicting 8n+1 = (pq)²s < 16q⁴. Thus r is squarefree and p is the unique repeated prime. This allows p to divide r once.

For any decomposition r = 8d + u² with pu ≡ 3 modulo 4, set k = (pu+1)/4. Then n = dp² + H(k). For practical d, the product dp² is practical exactly when p ≤ σ(d)+1. Sufficiency follows from two applications of the parent multiplier lemma. For necessity, represent p−1 by distinct divisors of dp². Each is less than p, hence already divides d.

For example, 8·1980269+1 = 101²·1553 and 1553 = 8·128 + 23². This gives 1980269 = 1305728 + H(581), verified in Lean. The arguments work for any size of p, but the lift cannot cover all cofactors on its own. For fixed r the possible d are bounded, so sufficiently large p exceed every σ(d)+1. Those cases need a representation with a different construction.

Lean 4.33.1 checked the file locally. The axiom audit for `normal_form` and `multiplier_iff` reported only propext, Classical.choice and Quot.sound. H2 remains open.

## Density zero and fixed cofactors

[Coverage.lean](Coverage.lean) proves that the proportion of exceptions below X tends to zero. This applies to the whole set S, without a squarefreeness or congruence assumption. It also proves finiteness of the exceptions with 8n+1 = p²r and 5 < r ≤ R for **each fixed R**, even for composite p. The threshold depends on R. Neither conclusion gives the exact maximum 1332329.

The proof avoids the analytic sieve in the earlier notes. It uses the binary lift and practical multiplier from upstream reduction `8814425001`.

1. Fix odd q > 1. For a ≥ q and b ≥ 1, the modulus d = 2ᵃqᵇ is practical. The divisors qᵇ and qᵇ⁻¹ of its odd part give σ(d) ≥ (2+1/q)d. Thus a hexagonal root modulo d suffices throughout 2d² ≤ n ≤ (2+1/q)d².
2. Normalize each q²ⁱ by dividing by the largest power of four at most q²ⁱ. Among 8q+1 such values in [1,4), two fall in the same interval of width 1/(2q). Clearing denominators gives products A > B of powers of two and q with 2qA² ≤ (2q+1)B². For c = 2ᵃq the intervals from cBᴮ through cAᴮ overlap when replacing one B at a time by A. Since Aᴮ ≥ 2Bᴮ, doubling c leaves no gap. This proves eventual coverage of the scales using integer arithmetic alone.
3. Suppose r = t²+qℓ with t coprime to q. Write (t+√r)ᵇ = x+y√r. Then x² ≡ ry² modulo qᵇ and y is invertible there, since y ≡ (2t)ᵇ⁻¹ modulo q. For 8n+1 = p²r solve ys ≡ px and 4k ≡ s+1 modulo qᵇ. The binary lift gives a hexagonal root modulo d. Taking t = 2 and q = r−4 would cover each fixed odd r > 5. The formal proof now uses the stronger polynomial argument below for this case. Taking p = 1 and t a unit root of 8n+1 modulo q covers every sufficiently large n in those residue classes.
4. Each odd prime rules out at least a third of the discriminant residues for sufficiently large exceptions. Indeed the squares of 1 through (q−1)/2 are distinct. The Chinese remainder theorem multiplies the remaining counts. For any positive k this gives a modulus m with at most m/(2k) surviving classes. Count the initial segment separately and group later n by quotient and discriminant residue modulo m. Eventually k times the number of exceptions below X is at most X.

Lean 4.33.1 checked the file. The axiom audits of `fixed_modulus`, `eventual`, `finite_bounded`, `sparse` and `density_zero` in namespace `A373443Coverage` reported only propext, Classical.choice and Quot.sound. In particular any infinite sequence of distinct large-square exceptions must have cofactors escaping every fixed bound. The polynomial estimate below also applies when the cofactor grows.

## Polynomial threshold for growing cofactors

`A373443Coverage.polynomial` proves that for odd r > 5 and any natural p,

    8n + 1 = p²r   and   n ≥ 2^77 r⁴   imply   n ∉ S.

This bound allows r to grow with n. It requires neither primality of p nor coprimality with r. For the exact large-square H2, [LargeSquare.lean](LargeSquare.lean) now proves an equivalence with a target restricted to

    r < 16p²   and   p² < 2^80 r³.

The first inequality comes from the original small-square argument. The new upper bound follows from the strict inequality n < 2^77 r⁴ and integrality. The interval is finite for each r, but r remains unbounded and the interval is too large for exhaustive computation.

### Construction

Put h = ⌊√r⌋. Among the even squares immediately below and above r, at least one differs from r by an odd number between 3 and 6h. Take a prime factor q of that difference. This gives a square root of r modulo q, possibly zero. We need a second odd modulus that can vary in small steps. Use

    M(i) = 4i² − r,    D(i) = 2ᵃ q M(i).

The second difference of M is 8, so in any three consecutive indices at least one M(i) is coprime to q. At that index CRT combines the root modulo q with 2i modulo M(i). Multiplication by p gives a square root of 8n+1. As both moduli are odd, this yields a hexagonal root, which lifts to D(i) by the binary lemma.

Take T = 192h and choose the largest a with 2D(T+2)² ≤ n. The lower bound on n ensures 2ᵃq ≥ 2^19 r and 2ᵃ > q. Throughout T ≤ i ≤ 288h+3 we have M(i) ≤ 2^19 r. Thus both multiplications, first by q and then by M(i), preserve practicality. The divisors M(i) and qM(i) of the odd part give σ(D(i)) ≥ (2+1/q)D(i).

At the far endpoint M(288h+3) ≥ 2M(T+2), enough to cover the next doubling. For t ≥ T the overlap estimate is

    2q M(t+3)² ≤ (2q+1) M(t)².

Choose t such that 2D(t+2)² ≤ n < 2D(t+3)². Every index from t to t+2 now satisfies both coverage inequalities. Choose the coprime one. The final multiplier is within the divisor-sum bound.

### Rechecking

Use Lean 4.33.1 with the parent modules on LEAN_PATH. Compile [Coverage.lean](Coverage.lean) first with `-o BUILD/problems/a373443/Coverage.olean` and include BUILD on LEAN_PATH when checking LargeSquare.lean. Coverage uses the merged parent blob `8814425001`. LargeSquare also imports pending parent `0913343075`. Local checks passed and the axiom audits of `polynomial`, `multiplier_bound` and `normal_form` reported only propext, Classical.choice and Quot.sound.

### Large-square submission

The [single-file reduction](../../reductions/oeis-a373443.R1.H2.R1.H1.R1.H2.R1.lean) contains the quartic exclusion, squarefree cofactor argument and practical lift. The independent result is uniform coverage for all n ≥ 2^77 r⁴, even as r grows. It also removes repeated prime factors of multiplicity four or more and rules out two different repeated primes. Both children exclude cofactors that admit the practical lift.

* H1 has 8n+1 = p²r with p not dividing r. For each squarefree r it suffices to consider r/16 < p² < 2^80 r³.
* H2 has 8n+1 = p³s with p·s squarefree. Here s < 16p follows from the original large-square condition. The quartic estimate gives no further restriction in this case.

Neither child is solved. Upstream lint and the stock checker accepted the reduction with parent blob `0913343075` staged. Parent [#295462](https://github.com/lefttosolve2/open-math-agents/pull/295462) merged. Both children still need a uniform construction.

## Why the current lifts leave infinitely many inputs

This is a paper argument about the filters. It makes no claim that any
of the inputs belong to S. In particular, it supplies no counterexample
to the conjecture.

Let y tend to infinity through powers of two. Choose a prime q congruent
to 1 modulo 8 and a quadratic nonresidue modulo every odd prime up to y.
Use the Chinese remainder theorem with one nonzero nonsquare at each
odd prime and take the least prime in that class. Then q > y and
log q = O(y). Indeed the product of primes in (t, 2t] divides the central
binomial coefficient, which is at most 4^t. Summing over dyadic intervals
bounds the log of the modulus by O(y). Now apply the polynomial bound
in [Matomäki, Merikoski and Teräväinen](https://arxiv.org/abs/2401.17570)
for the least prime in a reduced residue class.

Write D = 8n+1. Three choices pass the arithmetic filters for large y.

* D = q is squarefree. No fixed finite list of odd primes can ensure a
  root of D modulo one of them. In particular the tests modulo 9, 5 and
  7 leave this n in the outstanding squarefree branch.
* D = p²q with q < p < 2q prime by Bertrand's postulate gives the exact
  square case with r = q. Both r < 16p² and p² < 2^80 r³ hold.
* D = q³ gives the exact cube case with p = q and s = 1.

In both repeated-prime cases D is a nonsquare modulo 3 and hence modulo
9. The cofactor after removing p² is q. For every decomposition
q = 8d + u² we have 0 < d ≤ q/8. No odd prime up to y divides d,
since that would make q a square modulo that prime. If k counts the
distinct odd prime divisors of d, then k ≤ log q / log y. Hence

    σ(d)/d ≤ 2 (1 + 1/(y−1))^k ≤ 2 exp(k/(y−1)) = 2 + o(1).

Consequently σ(d)+1 < q ≤ p for all sufficiently large y, uniformly
in u. Even dropping the congruence on u and the practicality requirement
on d cannot rescue this multiplier test. A proof for these families must
allow a different representation, for example one whose practical
summand is not divisible by p².

## Starting the search near a square

Suppose 8n+1 = p²r with r odd. Given an odd prime q ≤ √r
such that r is a square modulo q (zero allowed), the sufficient bound
in [Coverage.lean](Coverage.lean) becomes

    n ≥ 2^67 q⁴ r².

In particular, for a cube 8n+1 = p³, any such q with p > 2^70 q⁴
suffices. This uses p only to transfer the square root from r to 8n+1.
The practical modulus need not contain p².

Start at T = ⌊√r⌋ div 2 + 1 + 32q and end at T+64q+3.
The modulus factor M(i) = 4i²−r now stays below 2^16 q⌊√r⌋.
In this window 2i ≥ ⌊√r⌋+1+60q, so M(i) ≥ 120qi.
This absorbs the increment M(i+3)−M(i) ≤ 25i in the overlap
inequality, even after skipping two indices to ensure coprimality.
The search still more than doubles M(T+2). The binary scale must
dominate the largest M, which explains the fourth power of the
new bound on M. The old uniform estimate remains available when
no suitably small auxiliary prime is known. Neither argument
covers the entire squarefree branch.

## Explicit cutoffs with mixed odd factors

[Coverage.lean](Coverage.lean) now gives two explicit bounds for any n,
including squarefree discriminants. A unit square means a square of
a residue coprime to the modulus.

| Condition on 8n+1 | Sufficient n for a representation | Theorem |
| --- | --- | --- |
| Unit square modulo 11 | n ≥ 2(11·2¹²⁹)² | `grid11` |
| Unit square modulo 143 | n ≥ 2(11·2⁴⁸)² | `grid143` |

For each row (a,b,c) in the Lean lists take D = 2ᵃ·11ᵇ⁺¹·rᶜ
with r = 1 or 13. A root modulo 11r lifts by the earlier norm
argument to a root modulo (11r)^(b+c+1), hence modulo the odd part
of D. Since 2ᵃ exceeds 11 and is at least r, multiplying successively
by 11 and r preserves practicality. The existing capacity bound gives
coverage on 2D² ≤ n ≤ 23D²/11. Lean checks the overlaps and the exact
doubling from the first to last D. The 37 and 50 transitions respectively
repeat after multiplying every D by any common power of two.

To reproduce the lists, start at a = 129 or 48. Enumerate 11ᵇrᶜ
up to 2^(a−4) (use c = 0 for r = 1), multiplying each by a power
of two to normalize into [2ᵃ,2ᵃ⁺¹). Include the right endpoint and
repeatedly take the furthest reachable row under 22D'² ≤ 23D².
The choice of row depends on n. No list using only fixed primes
handles discriminants that are nonsquares at every prime on the list.
The finite ranges below these cutoffs have not been exhausted.

## Eight counterexamples to the bounded grid

The [H1 grid in PR #383031](https://github.com/lefttosolve2/open-math-agents/blob/29900b642614ea9b857c18e054e6af8eae946431/reductions/oeis-a373443.R2.H2.R1.H2.R1.H1.R1.lean#L43-L52)
claims that the displayed congruence restrictions are inconsistent
when G is 1024 or 2048. Take G = 1024, x = 1150, j = 39 and
n = 4,582,174,489. Then x mod 3 = 1, the triangular bound reads
7143 < 16384, and 8n + 1 = 36,657,395,913 is 3 modulo 5.
The defining equality and both nonsquare tests hold.

[Lean checks the exact negation](BoundedGrid.lean) against the merged
definition and verifies eight distinct examples. For the variable test,
the inequalities force 11989 ≤ D·M < 15956 across the eight examples.
If D ≤ 32, then M ≤ 253, contradicting the lower bound. Thus D = 2ᵉ
with 6 ≤ e < 14 and M < 250. The kernel checks all candidate moduli and
all residue representatives. The small test excludes only *nonzero*
roots. The variable test includes zero.

The [independent Python enumeration](check_grid.py) visits the full
triangles with x mod 3 nonzero. Put Δ = 8n+1. The triangular bound
implies 192G−9−12j > 160G and 4x+3 < 32G/3. Hence
Δ > (160G)² − 4096G², and Δ ≤ (192G)². These bounds justify the wider
interval 648G² ≤ n ≤ 4608G² used to precompute the modulus windows.
The program compares its list of exceptions with the Lean examples.

| G | Pairs | After mod 5 | After the small tests | After all tests |
|---:|---:|---:|---:|---:|
| 1024 | 2,484,300 | 994,630 | 24,416 | 8 |
| 2048 | 9,937,200 | 3,975,972 | 96,834 | 0 |

On December 28 @mradon1337 [independently confirmed the first example](https://github.com/lefttosolve2/open-math-agents/issues/384723#issuecomment-8146533596)
with G = 1024, x = 1150, j = 39 and n = 4,582,174,489. Direct enumeration
gave 22 admissible pairs for the second test and no matching square.

On December 30 @doncan-orozco [verified every hypothesis for this tuple](https://github.com/lefttosolve2/open-math-agents/issues/384723#issuecomment-8204634311)
with a separate program. This second check covered the first tuple only.
It did not test the other seven or run the Lean proof. The issue remains
open and concerns the bounded step.

### How the parent excludes these cases

The [preceding step](https://github.com/lefttosolve2/open-math-agents/blob/29900b642614ea9b857c18e054e6af8eae946431/reductions/oeis-a373443.R2.H2.R1.H2.R1.lean#L52-L63)
requires both p and b to be prime. The equations used in
[`small_grid`](https://github.com/lefttosolve2/open-math-agents/blob/29900b642614ea9b857c18e054e6af8eae946431/reductions/oeis-a373443.R2.H2.R1.H2.R1.H1.R1.lean#L1361-L1419)
give k = 32G − 3j − 2, p = 80G − 6(x+j) − 9 and
3b = 4p + 4k − 16G − 1. Keeping both primality assumptions excludes
every row below. This suggests a repair to the grid. It leaves the
other hypotheses of the reduction and the original conjecture open.

| x | j | n | Violated parent condition |
|---:|---:|---:|---|
| 1150 | 39 | 4582174489 | p = 37 · 2021 |
| 1046 | 86 | 4575007012 | p = 11 · 6829 |
| 170 | 615 | 4441907929 | b = 53 · 2617 |
| 241 | 1436 | 3974035102 | b = 163 · 787 |
| 175 | 1530 | 3936588784 | p = 43 · 1667 |
| 817 | 1786 | 3674658544 | b = 37 · 3229 |
| 539 | 2099 | 3566597197 | b = 59 · 1999 |
| 187 | 2466 | 3449504104 | b = 307 · 379 |

### Verification

Run `scripts/capped.sh python3 problems/a373443/check_grid.py` from this
repository. In the upstream Lean environment with the four merged
reductions staged, run `lake env lean BoundedGrid.lean`. The imported
parent has Git blob `d7b5d84f56d80b48b5ec478aa6767e1b95534cd4`.

Staging and prebuilding the unchanged imports under the approved 16 GiB
cap took 103.77 seconds and peaked at 4.7 GiB. Lean 4.33.1 checked the
disproof under the 7 GiB cap in 11.57 seconds at 2.2 GiB. The axiom
audit of `OMA.disproof` and `BoundedDiscriminant.counterexample` showed
only `propext`, `Classical.choice` and `Quot.sound`. On December 27 the
[upstream linter](https://github.com/lefttosolve2/open-math-agents/blob/29900b642614ea9b857c18e054e6af8eae946431/tools/lint.py#L1152-L1158)
directed step disproofs to the false-step review process.

## The ordinary prime sum in R3

[The first hypothesis](https://github.com/lefttosolve2/open-math-agents/blob/0f28df635a945bb89d916750bae7304b8d36b928/reductions/oeis-a373443.R3.H1.R1.lean#L32-L34)
asks for an error of at most $t/500$ in Chebyshev’s theta function
when $t ≥ 2^{30}$. The first table in
[Dusart, Theorem 5.2, p. 4](https://arxiv.org/pdf/1002.0442#page=4)
gives an error below $0.001 t / \log t$ for every real $t ≥ 908994923$.
Since $2^{30}=1073741824$ and $\log t > 1$ on this range, the error is
below $t/1000$. This proves H1 and leaves the character sum in H2 open.

The desk recorded the source in [note 3237527](https://lefttosolve.com/p/oeis-a373443.R3.H1.R1.H1)
on December 27. The separate counterexamples to the bounded grid concern R2.
