# A384537 and the square gap

[OEIS A384537](https://oeis.org/A384537) asks whether a composite number can equal the concatenation of its prime factorization in two bases. [The first reduction](https://github.com/lefttosolve2/open-math-agents/pull/154207) by @iamxoghks leaves three hypotheses. [Our reduction](../../reductions/oeis-a384537.R1.H3.R1.lean) addresses H3, the case of n = pᵃq² for primes p < q and odd a ≥ 3.

The [direct proof of H3](../../proofs/oeis-a384537.R1.H3.lean) combines the reduction and both branches, importing only the merged R1. For each fixed a the reduction restricts possible collisions to p < max(25, a²). Both remaining systems involve only powers and inequalities between integers.

## Digit lengths

The tokens are p, a, q, 2. When a > q the parent's size bound proves uniqueness for a ≥ 18 using a⁴ ≤ 2^(a−1). For smaller a the kernel checks all bases up to a. Above a all suffix tokens occupy one digit, so concatenation strictly increases.

For a ≤ q use the parent's length bounds. The two bases b < c both exceed a. The length of q decreases strictly from at most three. A drop from three digits to one would give

    n < (p+1)b⁵ ≤ p b⁶ ≤ p c³ ≤ n

because b² ≤ q < c. Therefore q has two digits in one of the bases.

## An integer between consecutive squares

Call that base d. Put P = p^((a−1)/2) and C = a²P/p. Since a is odd and at least three, both are integers. The concatenation identity reads

    pP²q² = p d⁴ + a d³ + qd + 2.

Suppose p ≥ max(25, a²). Using q ≥ d gives P ≤ d by comparing both sides at P ≥ d+1. In particular 0 ≤ C ≤ P ≤ d. Put

    X = 4(2pP²q − d)
    Y = 8pP d² + 4aP d − C.

Expanding and substituting the identity gives

    X² − Y² = 16d² + 128pP² + 8aP d C − C².

This is positive. In units of pP d² the three positive terms are at most 1, 6 and 2, respectively, using 4a ≤ p and d ≥ P ≥ 25. Thus X² < (Y+1)², impossible for an integer square above Y².

## Three digits versus two

[The H2 proof](../../proofs/oeis-a384537.R1.H3.R1.H2.lean) removes the restriction on p for this pair of lengths. The two equations are

    pP²q² = (pb+a)b⁴ + qb + 2 = (pc+a)c³ + qc + 2.

Since b² ≤ q < b³, the first equation forces pP² ≤ pb + a. When a ≤ P this gives 2P² ≤ 2b + P. The second equation gives 2P²b⁴ < 3c⁴. Together these imply c ≥ P² for P ≥ 3 and c ≥ 2P² for P ≥ 8.

Now use d = c in the square calculation. Whenever k divides both 4 and P/p, both X and Y are multiples of k. With c ≥ P², a sufficient condition for Y² < X² < (Y+k)² is

    16p² + a³P² + 2pc ≤ 2kp²Pc.

For p ≥ 3 use k = 1 and a³ + 24 ≤ 18P. For p = 2 and a ≥ 7 use k = 4, c ≥ 2P² and a³ ≤ 48P. Both growth bounds follow by induction in steps of two starting with the smallest exponents.

For p = 2 and a in {3, 5}, k = 1 works for c ≥ 128. For the remaining c the Lean kernel verifies consecutive integers bracketing the positive real root of the quadratic in q. It checks both strict inequalities directly, so the trial formula needs no rounding assumption.

## Two digits versus one

[The H1 proof](../../proofs/oeis-a384537.R1.H3.R1.H1.lean) uses only the equation for the smaller base b, where b ≤ q < b². Put a = 3 + 2i, t = pⁱ and P = pt. With X and Y from the square calculation at d = b, define D = X − Y and

    M = 8p²Pq + a² − 8p²b² − 4apb.

Then D > 0, tM = 4b + D and M is odd. Write B = a³ + 32p. Comparing pP²q² with (p+1)b⁴ gives 2P ≤ 3b. In the identity for D(X+Y), use X+Y ≥ 16pPb² and 16b² ≤ 4pPb²D to obtain

    3p²bD ≤ 2BP,    p²D ≤ B,    pDM ≤ 4B + pD².

Eliminating b gives a second constraint that makes the search finite.

    2M + p²D² − 2apD − 2a² = P K,
    K = 16p²q − ptM² + 2pMD − 2aM.

For odd p, K is odd. For p = 2 and even t, K is 2 modulo 4. In the exceptional case p = 2 and t = 1, P is already 2. The bounds on D and M now imply P ≤ 16B². For i ≥ 6, the polynomial bound with p replaced by a² in B grows by a factor at most two per increment of i. Comparing at i = 48 for p ≥ 2 and i = 6 for p ≥ 128 gives i < 48 and p < 128. For the latter comparison p² ≤ 2B rules out i < 6.

The Lean kernel loops over these ranges. It checks just D ≡ a²t modulo 4, then just the single residue of 2M modulo P fixed by K's identity. Division recovers b and q. The completeness proof shows every actual solution would survive the divisions and be tested. The test allows extra candidates, including composite q, and finds no solution. No external primality certificate or native calculation is trusted.

## Scope

Together the two cases prove uniqueness for every pᵃq² with p < q prime and odd a ≥ 3. The other hypotheses of the original R1, including numbers with more distinct prime factors, remain outside this result.
