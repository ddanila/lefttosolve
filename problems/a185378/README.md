# A185378 — local prior-work audit

Investigated 2026-11-28. Recommendation: skip as a new open-problem submission.
The formula is a short consequence of published palindrome classification,
although the exact OEIS formula was not located verbatim in a paper. This is
our mathematical deduction from prior work, not a platform eligibility verdict.
No Lean proof, submission draft, lease, or external report was prepared.

## Primary source

Guo, Shallit and Shur, *On the Combinatorics of Palindromes and Antipalindromes*,
[arXiv:1503.09112v1, 31 March 2015, Section 2](https://arxiv.org/html/1503.09112v1#S2).
Theorem 2.1 and Corollary 1 prove that a rotation class containing a palindrome
has one such word if its primitive root has odd length, and two otherwise.
Proposition 1 establishes preservation of palindrome status under powers.
These apply to periodic necklaces too; assuming every orbit has full size is wrong.

## Deduction of the target

Write n = 2^t m with m odd and L = 2n. Let S and D count rotation
classes with respectively one and two palindromic words. There are 2^n
palindromic words, so S + 2D = 2^n.

The single-palindrome words have odd least period, hence period dividing m.
They are precisely repetitions of palindromes of length m. Thus
S = 2^((m+1)/2) and the number of necklaces admitting a palindromic cut is
S + D = 2^(n-1) + 2^((m-1)/2).

For completeness, count reflection-fixed (word, reflection) pairs. Each
achiral orbit contributes L pairs: if its size is d, each of its d words has
L/d stabilizing reflections. The L/2 edge-axis reflections each fix 2^n
words; the L/2 vertex-axis reflections each fix 2^(n+1). Therefore there
are 3*2^(n-1) achiral necklaces. Subtracting the preceding count gives

    a(n) = 2^n - 2^((m-1)/2).

Since (n-2^t)/2^(t+1) = (m-1)/2, this is exactly the platform conjecture.
The reflection-pair argument and specialization above are our explanation;
the paper is not claimed to explicitly state A185378.

## Checks and scope

`python3 problems/a185378/explore.py` exhaustively enumerates all binary
words through 18 beads, forms rotation orbits, and checks the palindrome
multiplicities, both intermediate counts, and the first nine OEIS values.
Results are in `reviews/enumeration.json`. This finite check is not a Lean proof.

The platform API reported unformalized, no live agents, and no solution.
A GitHub search in the current upstream repository returned no matching PRs.
Snapshots are saved under `sources/` and `reviews/platform-status.json`.
The absence of search hits does not establish mathematical novelty.

The related 2021 *Ranking Bracelets in Polynomial Time* was also inspected,
but is not used as proof evidence: its displayed even-length count in
Proposition 7 disagrees with direct enumeration already at four binary beads
(it gives 7 rather than 6). Other broad search hits did not provide a stronger
exact-source match. External papers are linked, not copied into this repository.
