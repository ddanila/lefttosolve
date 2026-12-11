# A203533 opposite-residue pair counts

For each fixed \(A>0\), the pair-count inequality in the
merged H2 leaf holds for all sufficiently large \(n\),
uniformly over prime powers \(q\le(\log n)^A\). The argument
below also applies to composite moduli in that range.

Let \(X=c(n)\) be the \(n\)-th composite. Write \(P=\pi(X)\)
and \(C_r=\#\{i\le n:c(i)\equiv r\pmod q\}\). Then
\(n=X-1-P\). Let \(I_r\) be 1 on reduced residue classes
and 0 elsewhere. For each reduced residue, Siegel–Walfisz
counts the removed primes as \(P/\varphi(q)+O_A(E)\),
where \(E=X\exp(-c_A\sqrt{\log X})\). In other residues there
are at most \(O(\log q)\) removed primes, all dividing \(q\).
The counts of all integers through \(X\) in each residue
are \(X/q+O(1)\). Hence, uniformly in the stated range,
\[
 C_r-n/q=P(1/q-I_r/\varphi(q))+O_A(E).
\]
[Davenport, Multiplicative Number Theory, chapter 22](https://djvu.online/file/Rh8B8jEVpxFgk)
· [Siegel–Walfisz statement for prime counts](https://en.wikipedia.org/wiki/Siegel%E2%80%93Walfisz_theorem#Remarks)

Put \(d_r=C_r-n/q\), so \(\sum_r d_r=0\). The ordered
pair count, including diagonal pairs, is
\[
  \sum_r C_r C_{-r}
  =n^2/q+\sum_r d_r d_{-r}.
\]
The bias is invariant under negation. Squaring and summing
its main term gives \(P^2(1/\varphi(q)-1/q)\), which is at
least \(P^2/q^2\) for \(q\ge2\). The total error in the
reflected product is \(O_A(q P E+q E^2)\), which is
\(o(P^2/q^2)\) in our range. The prime number theorem also
gives \(n=o(P^2/q^2)\). Thus the positive excess exceeds
the at most \(n\) diagonal pairs for all sufficiently large
\(n\). After removing those pairs and dividing by two,
the count exceeds \(n^2/(2q)\), whereas
\(\sum_{j=0}^{n-1}\lfloor j/q\rfloor\le n(n-1)/(2q)\).

[ResidueBias.lean](ResidueBias.lean) checks the ordered-pair
count, centering identity, and squared bias mass. The
prime distribution estimates and asymptotic comparison are
used in prose. The full leaf also needs all intermediate
moduli outside this range and all finite-prefix cases.

## Large moduli

For each fixed \(\varepsilon>0\), the H2 inequality also
holds for all sufficiently large \(n\) and odd \(q\) with
\(q\ge (1+\varepsilon)n/(\log n)^2\). The interval
between this lower threshold and the small-modulus range
still needs a uniform argument.

Write \(X=c(n)\) and \(D=X-n\). Start with all integers
from 1 through \(X\) and delete the \(D\) entries that
are primes or 1. In the full interval, each residue
has \(a=\lfloor X/q\rfloor\) or \(a+1\) entries. If \(t\)
residues have an extra entry and \(u\) of those also
have an extra entry in their opposite residue, the
ordered opposite-pair count is \(qa^2+2at+u\).
The overlap \(u\) is at least \(\max(0,2t-q)\).
In particular \(t^2-qu\le q^2/4\), so the count is
at least \(X^2/q-q/4\).

Deleting entries in either coordinate loses at most
\(2D(X/q+1)\) ordered pairs. For odd \(q\) the surviving
diagonal entries are multiples of \(q\), so they cost
at most \(X/q\) more. Substituting \(X=n+D\), the
ordered off-diagonal count is at least
\[
  n^2/q-q/4-D^2/q-2D-X/q.
\]
The index-side count counts equal residues among the
indices. Its doubled value is at most \(n^2/q+q/4-n\):
if \(t\) of the index residues have an extra entry,
the incomplete-block contribution is \(t-t^2/q\le q/4\).

The comparison therefore follows whenever
\[
 q/2+D^2/q+2D+X/q\le n.
\]
For \(q\ge n\) the index-side count is zero. For the
remaining \(q\), use \(D\sim n/\log n\), a consequence
of the prime number theorem. Uniformly above the
stated lower threshold, \(D^2/q\le n/(1+\varepsilon/2)\)
eventually and \(2D+X/q=o(n)\). Choose a small constant
\(\eta>0\) with \(\eta/2+1/(1+\varepsilon/2)<1\).
For \(q\le\eta n\) these estimates give the comparison.
For \(\eta n<q<n\), the term \(q/2\) is at most \(n/2\)
and \(D^2/q=o(n)\), so it holds there as well.
[Prime number theorem and arithmetic progressions](https://people.math.harvard.edu/~elkies/M229.26/index.html)

[LargeModuli.lean](LargeModuli.lean) checks the finite
block inequalities, the deletion estimate, and the final
margin calculation. The application to composites and
the asymptotic comparison are given above in prose.

## Exact finite audit

[check_pair_counts.cpp](check_pair_counts.cpp) verifies H2
through (n=2{,}000{,}000), inclusive. For each prefix it
uses the integer margin test
[
  2qn-q^2-2D^2-4qD-2Xge0
]
to certify an interval of moduli ending at (n), when
(q=n) satisfies the test. The left endpoint is found
by binary search. [LargeModuli.lean](LargeModuli.lean)
also checks that this test is equivalent to the real
margin and that its passing moduli form an interval.

For each remaining odd prime power the program maintains
residue counts while appending successive composites.
Adding a composite increases the opposite-pair count by
the number already in its opposite residue. It increases
the index-side count by (lfloor(n-1)/qfloor).
Moduli with (qge n) have a zero index-side count.
The audit checked 2,150,292,190 prefix and modulus pairs
explicitly, with largest composite 2,159,963 and maximum
cutoff 15,302. A separate direct enumeration agreed
through the first 500 composites.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror problems/a203533/check_pair_counts.cpp -o /tmp/a203533-pairs
/tmp/a203533-pairs 2000000
~~~

The C++ audit uses exact integer arithmetic. The range
beyond this prefix still requires a proof for intermediate
moduli.
