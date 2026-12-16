# A085264 and pairs of squarefree numbers

Let R(n) count the positive k with k² < n and n−k² squarefree.
[The remaining step](https://lefttosolve.com/p/oeis-a085264.R1.H4) asks
whether every integer j ≥ 101 occurs as R(n).

**Partial result.** For every sufficiently large j there is a prime p with
p² ≤ 16j² and

    j ≤ R(p²) ≤ j + O(j^0.52).

Thus the distances to the next attained levels grow at most sublinearly.
This does not show that the distance is zero. The counting identity below
is verified in Lean. The short-interval argument is a paper proof using
[Li's Theorem 3, with modulus 1](https://arxiv.org/pdf/2308.04458#page=35).

## Exact formula

[Pairs.lean](Pairs.lean) maps k to r = m−k. The factors r and 2m−r
of m²−k² have gcd equal to gcd(r,2m). Hence R(m²) counts 1 ≤ r < m
with r odd, coprime to m, and both r and 2m−r squarefree. For prime m
the coprimality condition is automatic.

## Averaging the truncation error

Write X for a large real number, H = X^0.52 and D = √X.
For odd primes p in [X−H,X], expand both squarefree indicators by
Möbius inversion. A pair of odd square divisors d² of r and e² of
2p−r must have coprime bases, by the preceding formula. For de ≤ D,
the conditions on r select one class modulo 2d²e² by CRT. Counting
1 ≤ r < p gives p/(2d²e²) with absolute error at most two.

There are O(D log D) such pairs. Extending the main term to infinity
costs O(X log D / D), since the sum of 1/(de)² for de > D is
O(log D / D) by summing first over e. Thus

    R(p²) = C p + O(√X log X) + E(p),
    C = (1/2) ∏_{odd primes q} (1−2/q²).

Here C > 1/4. Keep the factors 3, 5 and 7 and use
1 − 2∑_{n≥11} 1/n² ≥ 4/5 for the rest. The resulting lower bound
is (1/2)(7/9)(23/25)(47/49)(4/5) > 1/4.

Bound the absolute tail E(p) by counting the remaining pairs of square
divisors without signs. Summing over p gives an upper bound by the
number of positive tuples with

    d²u + e²v ∈ [2X−2H,2X],   de > D,   d²u,e²v ≤ 2X.

Each tuple determines at most one p. By symmetry take d ≥ e at a cost
of two. For given d,e there are at most 2X/d² choices for u and at
most 1+2H/e² choices for v. The first contribution sums to
O(X log X), since e ≤ d ≤ √(2X). The second is O(XH log D / D).
Consequently

    ∑_{p in [X−H,X]} |E(p)| ≪ X log X + √X H log X.

The cited prime-counting theorem supplies ≫ H/log X primes here.
For some such p the total error in R(p²) is therefore
O((X/H + √X) log² X) = o(H). With Y = j/C take X = Y + 3Y^0.52.
Then H is asymptotic to Y^0.52 and p−Y lies between
(2+o(1))Y^0.52 and 3Y^0.52. This gives both inequalities, and
p < 4j eventually because C > 1/4.

## Reproduction and limits

Compile statement blob 6562351bc8 as OMAStatements.S_oeis_a085264
under Lean 4.33.1 with the upstream Mathlib environment. Run
`scripts/capped.sh lean -j3 -DautoImplicit=false problems/a085264/Pairs.lean`
with that module on LEAN_PATH. The prime formula uses only propext,
Classical.choice and Quot.sound.

Run `scripts/capped.sh python3 problems/a085264/check_pairs.py`.
The pair formula agrees with direct counting through m = 141. Odd primes
p ≤ 10000 give 1060 distinct counts. Eleven levels between 101 and 120
are missed in this restricted sample. The estimate gives no explicit
threshold for the unrestricted question.

At the December 16 check the pending feed named #190299 for H4.
[The actual change](https://github.com/lefttosolve2/open-math-agents/pull/190299/files)
was only the nested reduction already on main at blob 670360ec91.
