# A384537 and the square gap

[OEIS A384537](https://oeis.org/A384537) asks whether a composite number can equal the concatenation of its prime factorization in two bases. [The first reduction](https://github.com/lefttosolve2/open-math-agents/pull/154207) by @iamxoghks leaves three hypotheses. [Our reduction](../../reductions/oeis-a384537.R1.H3.R1.lean) addresses H3, the case of n = pᵃq² for primes p < q and odd a ≥ 3.

For each fixed a we reduce an unbounded prime search to p < max(25, a²). The two remaining problems involve only powers and inequalities between integers. Neither needs the recursive digit or factorization definitions.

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

## What remains

H1 compares a quartic in b with a cubic in c. Here b ≤ q < b² and q < c, so the three-digit lower bound on b no longer applies. The gap condition above still gives an upper bound on b whenever b ≥ P². The full A384537 conjecture also requires the other branches of the parent.
