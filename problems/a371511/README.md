# A371511 — the least admissible digit sum

[Chai Wah Wu's conjecture](https://oeis.org/A371511) concerns the least prime
whose base $n$ digits contain $0,1,\ldots,n-2$ and omit $n-1$, for $n>3$.

The [arithmetic theorem](../../proofs/oeis-a371511.R1.H1.lean) applies even
when $n-1$ is allowed. The required digits contribute at least
$B=(n-2)(n-1)/2$. The presence of zero forces a prime to have more than
one digit. Its digit sum is congruent to it modulo $n-1$, hence coprime
to $n-1$.

Since $n-1$ divides $2B$, the sum $B$ is impossible. A prime common to
$n-1$ and $B+r$ must divide $2r$. For $r=1,2$ this leaves only 2.
When $n$ is odd, $B$ is odd precisely for $n\equiv3\pmod4$. Thus the
least admissible sum is $B+2$ in that class and $B+1$ otherwise.

The listed values for bases 4 through 20 all attain this bound. For
example, 8521 has base-six digits 103241 and sum 11, while 123323 has
base-seven digits 1022354 and sum 17.

The [reduction](../../reductions/oeis-a371511.R1.lean) leaves H2 open.
It requires a qualifying prime smaller than every qualifying prime whose
digit sum exceeds an admissible sum. The arithmetic result alone gives
neither existence nor this ordering.

## Comparing prefixes

The [H2 reduction](../../reductions/oeis-a371511.R1.H2.R1.lean)
proves the ordering for bases 4, 5 and 6. For every larger base it
suffices to find **one** qualifying prime below a fixed cutoff.
There is no need to test the primality of all earlier candidates.

| Bases | Exclusive cutoff | Leading digits followed by zeroes |
| --- | --- | --- |
| $n≥7$, $n\not\equiv3\pmod4$ | $(n^2+2)n^{n-3}$ | 102 |
| $n≥7$, $n\equiv3\pmod4$ | $((n^2+2)n+3)n^{n-4}$ | 1023 |

A shorter integer containing all required digits has exactly the
mandatory digit sum B. An n-digit integer below the first cutoff
begins with 100 or 101. Removing the third digit leaves all required
digits in exactly n−1 places, so its original sum was at most B+1.
Between the cutoffs, the first four digits are 1020, 1021 or 1022.
Removing the fourth digit gives the bound B+2. Both arguments work for
composite integers as well. The arithmetic lower bound on admissible
sums then implies the required ordering for a prime below the cutoff.

For bases 4 through 6 the checked witnesses are 73, 683 and 8521.
The intervals from the first cutoff through these witnesses contain
2, 9 and 314 integers respectively. Lean checks the digits directly,
excluding multiples of 2 or 3 for base six. The larger bases in
[Wu's table](https://oeis.org/A371511) motivate the two prefixes.
The two uniform existence statements are sufficient conditions.
A failure of either bound alone would not refute the original conjecture.

The stock checker accepted blob `eefff45b23` in 10.98 seconds.
[Receipt #101591](https://lefttosolve.com/r/101591) matches both hashes.
[Upstream PR #301811](https://github.com/lefttosolve2/open-math-agents/pull/301811) contains the same file.

## The original digit sum for bases 4 through 50

[Range.lean](Range.lean) combines the arithmetic bound and the prefix
comparison. For each base from 7 to 50, [Certificates.lean](Certificates.lean)
exhibits a prime below the relevant cutoff. The proof uses the least
qualifying prime only through its defining minimum property. It does
not need to compute that minimum or assume that the OEIS table is complete.

The search fixed the leading digits to 101 or 1022 and permuted the
unused digits. For base 50 it chose low digits successively to make
the predecessor divisible by a large power of two. This made the
remaining factorization smaller. The search accepted a prime only
when it could also certify the prime factors of its predecessor recursively.

The checked file contains all 44 witnesses and their recursive Lucas
certificates. The verifier adapts [the A236442 checker](../a236442/lucas.lean.in)
to variable exponent lengths. Lean also checks every required digit,
the absence of the forbidden digit, and the strict cutoff.
Run `bash problems/a371511/check-range.sh` from the repository root.
It exposes the prefix lemmas in a temporary module and leaves the
filed reduction unchanged. The two uniform bounds remain open above 50.

## No fixed finite set of primes suffices

[Sieve.lean](Sieve.lean) proves that for every positive M and every
base $n≥4M+3$, some integer below the appropriate prefix cutoff has all
the required digits, omits $n-1$, has the predicted digit sum, and is
coprime to M. For any finite set of primes take M to be their product.
Run `bash problems/a371511/check-range.sh --sieve` to reproduce the check.

Fix the prefix 101 or 1022 and put $D=4M+1$ in the units place.
The remaining digits include M disjoint pairs of consecutive values.
Put these pairs in consecutive positions immediately above D, and
fill the positions up to the prefix with the remaining digits.

Track reachable residues modulo M as each pair becomes available for
permutation. At each step the old residues remain available. Exchanging
the new pair also gives every old residue plus $w=n^{2i+1}(n-1)$,
where i counts the earlier pairs. The nonempty set cannot grow strictly
M times. At some step it is closed under addition of w.

Take a representative A there. No prime dividing both M and A divides
w. Indeed a prime dividing n would divide D, which is coprime to M.
A prime dividing $n-1$ would divide the digit sum, contrary to its
coprimality with $n-1$. Now let t be the product of primes dividing M
but not A. Then $A+tw$ is coprime to M. Its residue is reachable by
closure, so a valid arrangement survives the sieve.

The survivor can still be composite. In particular this argument
does not allow M to include all primes up to the square root of the
largest candidate at a given base.

## A bound independent of prime sizes

[Uniform.lean](Uniform.lean) lets an adversary choose up to k primes
**after seeing the base**. For every $n ≥ 14(k!)^2$ there is a qualifying
digit arrangement below the relevant cutoff, with exactly the predicted
digit sum, divisible by none of those primes. For two, three and four
primes the thresholds are 56, 504 and 8064 respectively.

Start with $h=k$ and $M=1$. While some remaining prime is at most
$h^2$, remove it, multiply M by it and decrease h by one. This preserves
$M(h!)^2 ≤ (k!)^2$. At termination at most h primes remain and all
are at least $m=h^2+1$. The lemma `budget` bounds the space needed by

$$(h+4)M+2+(h+1)(mM+1)+1 ≤ 14M(h!)^2 ≤ n.$$

Pick a units digit $D=(i+4)M+1$ for $0≤i≤h$. No prime dividing M
divides D, and each remaining prime excludes at most one i. This
handles every forbidden prime dividing n. Those dividing $n-1$ are
already excluded by the digit sum.

Reserve $h+1$ blocks of $mM+1$ consecutive digit values each. In each
block arrange an adjacent pair whose swap increases the number by
$M(n-1)t n^j$, where j is its lower position and $1≤t≤m$.
Choose t so the swap increments are pairwise distinct modulo each
remaining prime that divides neither n nor $n-1$. Each comparison
with a prior increment modulo one prime forbids at most one t.
There are at most h prior increments and h primes, hence fewer than
m comparisons even for the final block.

Apply the fixed-modulus sieve to the lower digits, keeping those blocks
intact. Each single swap preserves coprimality with M. Each remaining
prime blocks at most one of the $h+1$ choices or none at all, so some swap works.
Thus the minimum number of primes needed to cover all these arrangements
grows beyond every fixed bound. This still allows a different composite
factor for each arrangement. Run `bash problems/a371511/check-range.sh --sieve`
to check both sieve arguments.
