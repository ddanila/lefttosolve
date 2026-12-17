# Squares with digit sum nine and suffix 24

[The question](https://mathoverflow.net/questions/461569) concerns squares with small digit sum. The [Lean proof](../../proofs/mo-461569.R1.H3.R1.H3.lean) settles the single-power case H3 of the suffix reduction [#180486](https://github.com/lefttosolve2/open-math-agents/pull/180486).

Writing m = 2k + 1 and y = 10^k gives x² − 10y² = 1124. The solution x = 318 for m = 5 explains why testing powers modulo primes coprime to ten leaves a surviving exponent class. Instead, constrain the full pair (x,y).

For y ≥ 202, the map (x,y) ↦ (19x − 60y, 19y − 6x) preserves the equation and strictly decreases y while keeping both coordinates nonnegative. The key inequality 36x² ≤ 361y² reduces to 40464 ≤ y². Testing the 202 possible smaller y by integer square root leaves (42,8) and (318,100).

The inverse map has a single cycle through both seeds modulo 112. Its y coordinates in order are 8, 68, 0, 44, 104, 100, 0, 12. Thus 16 dividing y forces 7 to divide y. This excludes every k ≥ 4, and smaller k cannot give x > 375501.

The [two-power proof](../../proofs/mo-461569.R1.H3.R1.H4.lean) below settles H4. H1 and H2, the two digit-sum branches, are separate obligations.

## Two powers and the surviving residue classes

[Gap.lean](Gap.lean) proves necessary conditions for H4. Suppose x² = 10^a + 10^b + 1024, with x > 375501, a odd, b even and 4 ≤ b ≤ a. Then

* b ≥ 120, a ≥ 183 and 28a > 39b + 56.
* Either a ≡ 3 modulo 60 and b ≡ 0 modulo 120, or a ≡ 5 and b ≡ 2 modulo 120.

The sieve first tests squares at nine primes where 10^60 ≡ 1. Of 900 parity-compatible exponent pairs, five survive. Fermat's theorem at 9901 and 27961 rules out (35,32) and (5,50) respectively. Testing lifts modulo 120 at 73 and 137 leaves three pairs modulo 120.

Since 5 cannot divide both x−32 and x+32, one factor contains all of 5^b. Also 32 divides x for b ≥ 10. Consequently x+32 ≥ 32·5^b. Comparing squares gives 10^a > 100·25^b, and 25^28 > 10^39 gives the stated linear gap.

Both families contain small solutions before imposing the lower bounds, namely 45² = 10³ + 1 + 1024 and 318² = 10⁵ + 10² + 1024. Any finite set of tests modulo numbers coprime to ten admits arbitrarily large lifts of these examples, even with the gap. A full proof needs a further argument that uses the size or factorization of x. The constant term after extracting 10^a varies with b, so the two seeds in the H3 proof no longer suffice.

## Variable moduli for the two-power equation

The official Lean checker accepted [the full H4 proof](../../proofs/mo-461569.R1.H3.R1.H4.lean) in 96.43 seconds. It proves the exclusion even without the lower bound on x. Run [verify_gap.py](verify_gap.py) to reproduce the finite parts. The script uses integer arithmetic and checks entire cycles, with no bound on a or b.

Suppose x² = 1024 + 10^a + 10^b with a odd, b even, 4 ≤ b ≤ a. For each L in {120, 360, 480, 840, 1320}, the only possible exponent pairs modulo L are (3,0), (3+L/2,0), (5,2). The sieve enumerates parity-compatible pairs at 120 and lifts them separately to each other L. For every test prime p it verifies 10^L ≡ 1 and checks membership in the set of all squares modulo p.

The choice of family is consistent by reduction modulo 3. Thus there is a seed (A,B) in {(3,0),(5,2)} with both differences a−A and b−B divisible by 55440 = 16·3465, the lcm of the half-periods. Both differences are positive since b ≥ 4. Write them as 2^k·u and 2^k·v with k ≥ 4, u,v multiples of 3465 and at least one odd.

For any odd r dividing 3465 put t = 10^(r·2^k). Modulo t+1 the equation makes the following number a square.

| Seed | u even, v odd | u odd, v even | both odd |
| --- | ---: | ---: | ---: |
| (3,0) | 2023 | 25 | 23 |
| (5,2) | 100924 | −98876 | −99076 |

Indeed, division by r preserves parity. For every entry C except 25 the certificate finds an r with Jacobi symbol (C / (t+1)) equal to −1, impossible for a square. For fixed C it suffices to know 10^(2^k) modulo 4|C| by quadratic reciprocity. Starting at k = 4, the next state is the square of the current state modulo 4|C|. The first repeated state ends the check.

### The entry 25

Use t²+1 instead. Here t² ≡ −1, so 10^a contributes ±1000t with the sign positive precisely when ru ≡ 1 modulo 4, since r is its own inverse modulo 4. Also 10^b contributes +1 if 4 divides v and −1 otherwise. In the first case divide out the square 25, which is invertible modulo t²+1. Thus c + s·d·t must be a square, with (c,d) either (41,40) or (1023,1000), and s the sign just described.

Put M = t²+1, D = dt + sc and N = c²+d². The odd number D is positive. Since M ≡ 1 modulo 4, negating the numerator preserves its Jacobi symbol. Reciprocity therefore implies (M / D) = (D / M) ≥ 0. Multiplication by d² preserves nonnegativity, but d²M ≡ N modulo D. Hence (N / D) ≥ 0.

For each pair and each odd residue of u modulo 4 the certificate finds an r giving (N / D) = −1 at every state modulo 4N. This contradiction eliminates the last case. The finite work is independent of the size of a and b.

## The negative root modulo 50

The [two-and-three argument](TwoThree.md) now has a [Lean reduction](../../reductions/mo-461569.R1.H3.R1.H2.R1.lean) for H2. It proves that x² = 2·10^a + 3·10^b + 4 forces x ≤ 48, even if a = b. Thus the product k(25k−2) cannot have a single 5 or a 2 and a 3 as its only nonzero digits for a candidate above the threshold. The official checker accepted the reduction in 33.32 seconds. [Receipt 98373](https://lefttosolve.com/r/98373) records intake.

### One and four

**MO 461569** · The one-and-four decimal exclusion for the negative root modulo 50. [Proof](../../proofs/mo-461569.R1.H3.R1.H2.R1.H1.lean) filed with [receipt #103835](https://lefttosolve.com/r/103835) and [#308473](https://github.com/lefttosolve2/open-math-agents/pull/308473) after [#296048](https://github.com/lefttosolve2/open-math-agents/pull/296048) merged.

The [Lean proof of H1](../../proofs/mo-461569.R1.H3.R1.H2.R1.H1.lean) treats x² = 10^A + 4·10^B + 4 with x = 50k−2. A periodic residue test forces A even and, if B is odd, A ≡ 2B modulo 8. The sign of x matters because the positive family x = 10^m+2 survives the test.

If the larger exponent is even, write its term as L² with L equal to 10^m or 2·10^m. Let n be the smaller exponent. Comparing with (L+1)² gives n ≥ m. The factor x−2 is prime to 5, so 5^n divides x+2. Thus x+2−L is a positive multiple of 5^m. The upper bound on x from the two powers of ten makes this gap too small.

Otherwise B > A = 2m. Then m is odd and B−m = 4j. Squares modulo 16 exclude m = 1. For m ≥ 3 set r = 2^(m−2), s = (x+2−10^m)/(4·5^m) and w = (x+10^m−2)/4. Factoring the difference of squares gives

- sw = r((10^j)^4+1)
- w+1 = 5^m s + 2r·5^m.

Every prime dividing (10^j)^4+1 is 1 modulo 8 because 10^j has order eight modulo that prime. Exactly one of s and w is odd. Hence their residues modulo 8 are 1 and r in some order. Neither order satisfies the second equation since 5^m ≡ 5 and r ≡ 0 or 2.

The remaining H2 asks about products with at least three nonzero digits. The possible partitions of five are 3+1+1, 2+2+1, 2+1+1+1 and 1+1+1+1+1.

## The positive root modulo 50

For x = 50k+2 the [positive reduction](../../reductions/mo-461569.R1.H3.R1.H1.R1.lean) reuses the two-and-three argument from [#296048](https://github.com/lefttosolve2/open-math-agents/pull/296048). The sign changes which factor contains the powers of five in the one-and-four equation. Now 5^n divides x−2, where n is the smaller exponent.

When the larger exponent is 2m, let L² be its term. The gap estimate gives m ≤ n, 5^n ≤ 2·10^m and n < 2m. Therefore 10^n ≤ 4^m·10^m. Since L < x and both x−2 and L are divisible by 5^m, either x = L+2 or x ≥ L+2+5^m. The latter would make x²−L² larger than 4·10^n+4 for m ≥ 5. The threshold on x rules out smaller m.

If L = 10^m this gives k = 2·10^(m−2), as required. If L = 2·10^m it requires 10^n = 8·10^m, which lies strictly between consecutive powers of ten.

Thus H1 only concerns x² = 10^(2m)+4·10^b+4 where m is odd, m ≥ 3, b > 2m, b ≡ m modulo 4 and 5^(2m) divides x−2. H2 concerns at least three nonzero digits in k(25k+2).

[Receipt #98383](https://lefttosolve.com/r/98383) and [PR #296082](https://github.com/lefttosolve2/open-math-agents/pull/296082) track this reduction. The official checker accepted it in 36.36 seconds.

### A quadratic gap in the odd case

[OddGap.lean](OddGap.lean) proves that any solution of the first child of #296082 satisfies **m ≥ 7, b ≡ m modulo 8, b ≥ 6m²**. This implies b ≥ 295 and x > 10^147. The argument works for unbounded m. It does not settle the child.

A Jacobi sieve with period 32 strengthens the phase condition to b−m = 8j. Write

- z = (x+2−10^m)/4,
- w = (x+10^m−2)/(4·5^m),
- r = 2^(m−2).

Then zw = r((10^j)^8+1) and 5^m w+1 = z+2r·5^m. Every prime factor of (10^j)^8+1 is 1 modulo 16 by multiplicative order. The odd factor among z,w is therefore 1 modulo 16 and the other is r modulo 16. The linear equation rules out m = 3 and m = 5 and forces w even. Thus x ≡ 2 modulo 8.

Put t = (x−2)/4 and u = 10^(2m)/16. Both are multiples of ten and 4(t(t+1)−u) = 10^b. For b < 4m we have t ≡ u modulo 10u and t < 10u. For 4m ≤ b < 6m we have t ≡ u modulo u² and t < u². Either gives t = u and hence 64·10^b = 10^(4m), impossible.

For larger b, choose even k ≥ 2 so that 2m(k+1) ≤ b < 2m(k+3). Let C be the Catalan generating function and let S be u times the first k terms of C(−u). Since C = 1+XC², we have S(S+1) ≡ u modulo u^(k+1). The same holds for t. The factor t+S+1 is prime to ten, so u^(k+1) divides t−S.

If b < 6m², oddness of m gives k+3 ≤ 3m. The Catalan coefficient bound gives |S| ≤ 4^k u^k ≤ u^(k+1)/4. The last term has negative sign and dominates all earlier terms, so S ≤ 0. The upper endpoint for b gives 2t ≤ u^(k+1). Now t−S is a positive multiple of u^(k+1) strictly smaller than that modulus.

For larger k this coefficient estimate loses control of the residue of S. A further step needs a bound on the residue itself or an independent upper bound on b.

### Upper bound on the power of two in the gap

[DecimalGap.stronger](OddGap.lean) raises the necessary bounds to
**m ≥ 15, b ≥ 1351 and x > 10^675**. The exclusions for m = 7, 9,
11 and 13 cover all b without a search cutoff.

For every possible m, `cutoffPhase` gives

$$3 ≤ v_2(b-m) ≤ m-3.$$

For the upper bound assume $2^{m-2}$ divides $b-m$. Put
$i=(b-m)/2^{m-2}$ and $y=10^i$. Every prime p dividing
$y^{2^{m-2}}+1$ is odd and y has order $2^{m-1}$ modulo p.
Thus every divisor of $10^{b-m}+1$ is 1 modulo $2^{m-1}$.
With the earlier notation, z is odd, so it is such a divisor.
The linear relation $5^m w+1=z+2^{m-1}5^m$ then forces
$2^{m-1}$ to divide w. This contradicts the exact power $2^{m-2}$
in zw.

For each of the four excluded m, start at $b≡m$ modulo 8.
If the congruence holds modulo s but fails modulo 2s, b has just one
possible residue modulo 2s. Choose a multiple L of 2s. For every lift
of this residue modulo L, a Jacobi symbol of the proposed square is
negative at one of the listed odd moduli. Lean checks both the finite
table and that ten raised to L is 1 modulo each modulus. For example,
when m = 7 the modulus 1409 excludes b = 15 or 31 modulo 32.
Then 97, 577 and 19 together exclude all 18 lifts of 23 modulo 32
to residues modulo 576. That would give $32∣b-7$, already impossible.

For m = 9, 11 and 13 the respective contradictions occur at 128, 512
and 2048. The proof for m = 13 uses periods up to 86016. A uniform
way to force these lifts for arbitrary odd m remains open. The earlier
quadratic gap gives $b≥6·15^2$ and parity raises this to 1351.

Run `scripts/capped.sh lean -j3 -DautoImplicit=false problems/mo-461569/OddGap.lean`
in the upstream mathlib environment. Both new axiom checks report only
propext, Classical.choice and Quot.sound.

### Uniform lifts for odd exponents

[DecimalGap.phase64](OddGap.lean) treats every pair of odd exponents
$m<b$ satisfying $x^2=10^{2m}+4·10^b+4$. It gives $64∣b-m$
without a cutoff on either exponent.

For $g=8,16,32$ suppose that g divides the gap but 2g does not.
Then $2m≡2b+2g$ modulo 4g. Only the odd residues of b need testing
at this first period. Store the surviving pairs of residues of $(2m,b)$.
When the period L changes to nL, each coordinate can independently
increase by $iL$ with $0≤i<n$. The lemma `nextPeriod` checks that all
possible pairs survive into the next list unless a negative Jacobi
symbol rules them out. The final list is empty in each case.

| g | Periods | Pairs retained at each step |
| --- | --- | --- |
| 8 | 32, 96 | 1, 0 |
| 16 | 64, 192, 384, 1152, 5760, 11520, 80640 | 16, 16, 15, 3, 3, 1, 0 |
| 32 | 128, 384, 768, 2304, 11520, 23040, 161280 | 64, 55, 10, 5, 3, 1, 0 |

For m = 15 two additional lifts give $b≡15$ modulo 256.
The first such b above the quadratic cutoff 1350 is 1551.
For odd m above 15 the quadratic cutoff alone is at least 1734.
This gave the earlier bounds **b ≥ 1551 and x > 10^775** on the positive
odd branch.

### One more bit from quadratic reciprocity

In [OddGap.lean](OddGap.lean), the strengthened `cutoffPhase` proves
$2^{m-3} \nmid b-m$ for every solution of the positive odd branch.
Write $k=m-3$ and suppose instead that $b-m=2^k i$. Set $y=10^i$.
The odd factor $z$ above divides $y^{2^k}+1$.

Every prime divisor $p$ of this last number has the form
$p=1+2^{k+1}a$. Euler's criterion gives $(y/p)=(-1)^a$.
The same sign rule holds for every divisor, with the Jacobi symbol
in place of the Legendre symbol. Indeed, the coefficient of $2^{k+1}$
in a product of two such numbers is $a+b+2^{k+1}ab$, of parity $a+b$.
The lemma `signedOrder` proves this by multiplicative induction.

Now $z$ is 1 modulo 8 by the order bound and 1 modulo 5 by the linear
relation between $z$ and $w$. Thus $(10/z)=1$ by quadratic reciprocity,
so $(y/z)=1$. The sign rule gives $z≡1$ modulo $2^{m-1}$.
The same linear relation forces $2^{m-1}$ to divide $w$, contradicting
the exact valuation of $zw$.

Starting from $64∣b-m$, the kernel checks successive modular tests for
$m=15,17,19$ up to moduli 4096, 16384 and 65536 respectively.
Each would force $2^{m-3}∣b-m$, so all three are impossible for every b.
At $m=21$ the tests give $b≡21$ modulo 2048. Together with $b≥6m²$
this requires $b≥4117$. At $m=23$ the first candidate above the quadratic
bound in the required class modulo 64 is 3223. Larger odd m give at least
3750 directly. Thus `combined` requires **m ≥ 21, b ≥ 3223 and x > 10¹⁶¹¹**.
The open range is $6≤v_2(b-m)≤m-4$.
