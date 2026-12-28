# Gaussian scans for MO 191889

The pinned leaf H2 asks to exclude primitive positive solutions of \(x^4+y^4=b^3k^2\) in a bounded region. The scan covers every permitted cofactor for \(10^9\le b\le30{,}071{,}232{,}849\) and separately covers \(k=337\) for \(10{,}000<b\le30{,}071{,}232{,}849\). The rest of H2 has \(b<10^9\) and \(k>337\). Elkies and Goel's published computation establishes the broader minimality statement. [Published proof](https://people.maths.bris.ac.uk/~jb12407/ANTS-XV/papers/ANTS-XV_elkies-goel.pdf) · [Pinned reduction](https://github.com/lefttosolve2/open-math-agents/blob/a4e0dbf7e55f94fb328a79f9f6263d1c1ff13182/reductions/mo-191889.R1.H3.R1.lean)

Set \(z=x^2+iy^2\). The norm \(b^3k^2\) is odd. The Gaussian gcd of \(z\) and its conjugate divides \(2x^2\) and \(2iy^2\), so it is a unit by primitivity and oddness. Every rational prime of the norm splits because it is \(1\bmod8\), and only one of its two Gaussian prime factors divides \(z\). Assign its exponents in \(b\) and \(k\) to that same factor in \(\alpha\) and \(\beta\), respectively. Unique factorization then gives \(z=u\alpha^3\beta^2\) with norms \(b\) and \(k\), where \(u\) is a unit. The coordinates of \(\beta\) are coprime since a common prime would force both conjugate factors to divide \(z\).

Units and conjugation allow \(\alpha=r+is\) with \(r\ge s\ge0\). For each \(k\), enumerate \(\beta=a\pm id\) with \(a\ge d\ge0\) and \(a^2+d^2=k\). This covers all placements of \(\beta\) up to units, which only swap or negate coordinates in the product. The search allows both signs without enforcing the shared-prime orientation of \(\alpha\) and \(\beta\), giving a superset.

The strict cutoff on \(b^3k^2\) gives \(k\le1757\) for \(b\ge10^{10}\). For each \(k\), integer binary search bounds the norm of \(\alpha\). The scan checks each \(r\) in the annulus and uses a residue table modulo \(64\cdot3\cdot5\cdot7\) to enumerate possible \(s\). The table checks \(b\equiv1\pmod{16}\) and whether both product coordinates can be signed squares. Additional local square tests precede exact square and gcd checks. The bounds give \(|\alpha^3\beta^2|<\sqrt{3088257489493360278725196965477359217}\), and every product term in either coordinate is bounded by the same norm, so signed 64-bit coordinate arithmetic suffices.

The additional prime tests are intersected as bitsets, one bit for each point of a wheel progression. In a timed default run this took 8.3 seconds versus 24.4 seconds for the previous scalar sieve. The default and fixed-cofactor outputs matched the earlier scans byte for byte. The run from \(10^9\) bounded \(k\) by 55,572 and processed 1,901 normalized Gaussian representations of \(k\), testing both conjugate signs. All 316 square-coordinate hits were nonprimitive. An independent integer check verified the original equation and nontrivial gcd for each hit, and all 41 hits from \(b\ge10^{10}\) reappeared.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror problems/mo-191889/check_gaussian.cpp -o /tmp/lts-mo-191889-gaussian
scripts/capped.sh /tmp/lts-mo-191889-gaussian
scripts/capped.sh /tmp/lts-mo-191889-gaussian --k337
scripts/capped.sh /tmp/lts-mo-191889-gaussian --lower 1000000000
```

## Lean certificate for \(k=337\)

[FixedCofactor.lean](FixedCofactor.lean) proves `noCofactor337` for every \(b\le30{,}071{,}232{,}849\). It uses the pinned reduction's Gaussian descent and verified bit sieve with \(A=-175\), \(D=288\) and signed grid origin 173,424. The mod-16 and mod-9 tests leave 24 classes modulo 48. Fifteen square and coprimality gates plus a coprimality gate at 337 eliminate the entire signed grid. The latter gate only rejects entries where both cubics vanish modulo 337.

Lean 4.33.1 with the repository's Mathlib cache checked the standalone theorem in 35 seconds through `scripts/capped.sh`. Its axiom audit reported `propext`, `Classical.choice` and `Quot.sound`. This is a checked component of H2. The platform checker still needs a complete proof that covers the other cofactors.

## Upstream work on December 7, 2026

The live wiki frontier still identified H2 as the remaining leaf. The exact R5 reduction from open [#222355](https://github.com/lefttosolve2/open-math-agents/pull/222355), blob `cf6192e332a3` at head `68f905a09a9f`, requires a Gaussian representation whose coordinates are quadratic residues at every prime divisor of \(b\). It also supplies 370 excluded semiprimes. Its H1 still covers the remaining census with these extra hypotheses. The sibling R3 reduction in open [#220152](https://github.com/lefttosolve2/open-math-agents/pull/220152), blob `7f990f5d8c9e`, files the case \(337\le k<697\) as H1 and also includes an H1 proof file. That range covers the locally verified fixed cofactor. The R4 reduction in open [#220749](https://github.com/lefttosolve2/open-math-agents/pull/220749), blob `a9c9b8b4e4ef`, excludes divisibility by certain large products of three admissible primes. The R5 coordinate test targets a separate necessary condition.

## Linear test for Gaussian coordinate residues

The coordinate condition in the open R5 reduction admits
a linear test over \(\mathbb F_2\). For each prime
\(p\mid b\) choose \(p=a_p^2+d_p^2\) and set
\(s_p=a_p/d_p\pmod p\), so \(s_p^2=-1\).
Choose a bit \(e_p\) to indicate whether the corresponding
Gaussian prime is conjugated in a representation of \(b\).
These choices give all representations up to units.
The units preserve the residue condition because
\(p\equiv1\pmod8\).

At \(p\), evaluate the Gaussian product at the root
\((-1)^{e_p}s_p\). Its own factor evaluates to
\(2a_p\), while evaluation at the other root is zero.
The real coordinate is half the nonzero evaluation,
and the imaginary coordinate differs from the real
one by a fourth root of unity modulo \(p\).
That root is a square because \(p\equiv1\pmod8\).
For \(q\ne p\), the nonzero factor is
\(a_q+(-1)^{e_p+e_q}d_qs_p\). The two possible
values multiply to \(q\pmod p\), so conjugating toggles
the Legendre bit precisely when \(q\) is a nonresidue
at \(p\). With \(\lambda_p\) denoting the Legendre bit,
the equation at \(p\) is
\[
  \sum_{q\ne p}\lambda_p(q)(e_p+e_q)
  =\lambda_p(a_p)+\sum_{q\ne p}\lambda_p(a_q+d_qs_p).
\]
Quadratic reciprocity makes the coefficient matrix
the binary Laplacian of the graph joining pairs that
are mutual nonresidues.

The right side always has even total parity. In the
all-unconjugated representation \(b=A^2+B^2\), the
sum of the right-hand sides is the Jacobi bit of
\(A\) at \(b\). Removing the sign and powers of two
preserves the symbol since \(b\equiv1\pmod8\).
Reciprocity then replaces it by the symbol of
\(b\equiv B^2\) at the odd part of \(A\), which is
one by primitivity. In particular a prime alone
passes. More generally a Laplacian of rank one less
than its size accepts every such right-hand side.
A rank-deficient Laplacian still requires the exact
linear consistency test.

[check_gaussian_residues.py](check_gaussian_residues.py)
compared the linear test with direct Gaussian enumeration
for all 15,043 admissible squarefree parameters between
10,001 and 600,000. It reproduced the 370 excluded
semiprimes with \(b\equiv1\pmod{16}\) and excluded seven
products of three primes as well. Through ten million,
the linear test excluded 6,858 parameters satisfying
\(b\equiv1\pmod{16}\). Of these, 6,506 have two prime
factors, 349 have three, and three have four. An independent direct enumeration matched the linear test on all 56,450 composite parameters in this range.

```sh
scripts/capped.sh python3 problems/mo-191889/check_gaussian_residues.py
scripts/capped.sh python3 problems/mo-191889/check_gaussian_residues.py --upper 10000000
```

These exclusions apply for every cofactor under the R5
coordinate condition. A consistent system proves only
that the parameter survives that condition.


## Tunnell count below one hundred million

H2 assumes a positive rational right triangle of area \(2b\).
Since \(b\) is odd and squarefree, Tunnell's necessary
condition for the even congruent number \(2b\) requires
`2C = D`, with \(C\) and \(D\) counting representations
of \(b\) by \(4x^2+y^2+32z^2\) and \(4x^2+y^2+8z^2\)
respectively. This use of the theorem is unconditional.
[Statement of Tunnell's criterion](https://www.math.rug.nl/~top/Chandrasekar.pdf#page=11)

For \(b\equiv1\pmod8\), \(x\) is even and \(y\) is odd.
Writing \(x=2v\) and \(|y|=2j+1\) compresses the index
to \((b-1)/8\). The difference \(2C-D\) counts even
\(z\) with positive sign and odd \(z\) with negative
sign. The corresponding coefficient is obtained by
multiplying the three series
\[
  Bigl(sum_{v\in\mathbb Z} t^{2v^2}\Bigr)
  Bigl(2\sum_{j\ge0} t^{j(j+1)/2}\Bigr)
  Bigl(sum_{z\in\mathbb Z}(-1)^z t^{z^2}\Bigr).
\]
The number-theoretic transform pads to the full product
length. Each signed coefficient is bounded in absolute
value by twice the number of possible pairs \((v,z)\),
which is below the transform prime 469,762,049 throughout
the supported range. Thus a zero coefficient modulo that
prime is an exact zero. The program checks the coefficients
against direct enumeration through \(b=10{,}000\).

Through \(10^8\), the necessary condition retained 80,956
of the 1,006,971 squarefree parameters with all prime
factors \(1\bmod8\) and \(b\equiv1\pmod{16}\). Applying
the separate Gaussian coordinate condition to those
80,956 parameters left 72,351. The transform rerun at
\(10^7\) produced the identical prefix. Lean checks the exact coefficient identity in
[TunnellCompression.lean](TunnellCompression.lean). The theorem
`coeff_tunnell_difference` counts both signs of the odd ordinate using
signed triangular indices and equates the resulting coefficient to
`2C - D` for every \(b\equiv1\pmod8\). Its axiom audit reports
`propext`, `Classical.choice`, and `Quot.sound`. Applying it to H2
still requires the analytic necessity theorem in Lean. The C++ transform
and the finite exclusion output also remain outside the Lean proof.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror problems/mo-191889/check_tunnell.cpp -o /tmp/lts-mo-191889-tunnell
scripts/capped.sh /tmp/lts-mo-191889-tunnell 100000000
```

## Published minimum and its consequences for H2

[Elkies’s original question](https://mathoverflow.net/questions/191889) asks for the least powerful integer that is a sum of two coprime fourth powers. The [published result](https://link.springer.com/article/10.1007/s40993-022-00415-9) specifies $N>1$, excluding the degenerate pair $(0,1)$. For coprime integers this is equivalent to taking positive bases up to signs, since a zero base forces the other to be a unit. The Lean root explicitly takes positive bases. [Elkies and Goel, pp. 1 and 3](https://people.maths.bris.ac.uk/~jb12407/ANTS-XV/papers/ANTS-XV_elkies-goel.pdf#page=3) give the minimum and the extent of the completed computation. Sections 2–4 explain their candidate list and search.

Write $N_1=3088257489493360278725196965477359217$. I checked the boundary by integer arithmetic. The pair $(427511122,1322049209)$ is coprime, and its sum of fourth powers equals $17^3(73993169\cdot338837713)^2=N_1$. Thus one needs the strict inequality in the exclusion. For an example of a shared prime, $b=k=17$ gives exponent five. The proof below does not require $b$ and $k$ to be coprime.

The [original H2](https://lefttosolve.com/p/mo-191889.R1.H3.R1.H2) uses $10000<b\le30071232849$ and $k\ge337$. The additional bound when $b>29155558369$ is $k=337$. I checked the upper endpoint directly. At $k=337$ the inequality $b^3k^2<N_1$ alone permits $b\le30071232873$. Of the 24 integers after the stated upper endpoint, only $30071232865$ is 1 modulo 16. It is divisible by 5, contradicting the norm filter modulo 5. The [filtered cap](https://github.com/lefttosolve2/open-math-agents/blob/8e31cd0ce4e883cc6538d4acb10e8fa28475f1cc/reductions/mo-191889.R1.H3.R1.lean#L1971-L1974) therefore differs from the raw cube root.

The following hypotheses of @bigdegenenergy’s reductions have different cutoffs.

- [H2 of the four-prime case](https://lefttosolve.com/p/mo-191889.R1.H3.R1.H2.R1.H4.R1.H4.R1.H1.R1.H2) assumes $208296992\le b\le6682471684$, four distinct prime factors with each $p\le4395$ and $b/p\ge1520416$, and $3217\le k\le584564$.
- [H4 of its parent split](https://lefttosolve.com/p/mo-191889.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4) assumes $10000<b\le6682471684$, at most three prime factors or some prime divisor $p$ with $b/p<1520416$, and $k\ge3217$.

Both exclude $0<x<y\le1325648472$ coprime with $x^4+y^4=b^3k^2<N_1$, subject to additional squarefreeness, prime, residue and triangle restrictions. This is a more restricted question than the published one. Every prime dividing $b^3k^2$ occurs to exponent $3v_p(b)+2v_p(k)\ge2$. Both ranges force $b,k>0$ and $b^3k^2>1$. Thus any counterexample in either range would contradict the published minimum. The extra filters are immaterial to this implication. These are literature checks, separate from the partial Lean and Gaussian calculations above.

[R4.H1](https://lefttosolve.com/p/mo-191889.R1.H3.R1.H2.R4.H1) keeps the full $k\ge337$ assumptions and adds an exclusion on products of three distinct primes dividing $b$. It is covered by the same lower bound without using that exclusion. By December 28, [#220749](https://github.com/lefttosolve2/open-math-agents/pull/220749) had merged with this reduction and R4.H2, leaving H1 open. The root and two other nodes already had reports and were left alone.

### Review record on December 28

For each target the comparison used the exact declaration, live brief and matching step data. I checked the 172 changed files in all 51 matching PRs, all ten current settled files, enclosing proof paths, site receipts and the desk before requesting each assignment. No pending proof matched. Each report was stored on the desk under the authorized account, and the [public register](https://lefttosolve.com/api/solved-elsewhere) confirmed all four source URLs. The timestamps below are UTC. They record publication for review and carry no Lean proof credit.

| Step | Pinned declaration | Desk note | Listed |
| --- | --- | ---: | --- |
| Four-prime H2 | [R1.H3.R1.H2.R1.H4.R1.H4.R1.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/d55406a94363a74a2c5d21a41fd2925f7405db4d/reductions/mo-191889.R1.H3.R1.H2.R1.H4.R1.H4.R1.H1.R1.lean#L37) | 3300071 | 17:33:43 |
| H4 | [R1.H3.R1.H2.R1.H4.R1.H4.R1](https://github.com/lefttosolve2/open-math-agents/blob/8e31cd0ce4e883cc6538d4acb10e8fa28475f1cc/reductions/mo-191889.R1.H3.R1.H2.R1.H4.R1.H4.R1.lean) | 3300202 | 17:34:51 |
| Full cofactor H2 | [R1.H3.R1](https://github.com/lefttosolve2/open-math-agents/blob/8e31cd0ce4e883cc6538d4acb10e8fa28475f1cc/reductions/mo-191889.R1.H3.R1.lean#L47) | 3300286 | 17:37:24 |
| Triple-product exclusion H1 | [R1.H3.R1.H2.R4](https://github.com/lefttosolve2/open-math-agents/blob/f9d90bb679b88e8755e8a156695a098bfc3948f3/reductions/mo-191889.R1.H3.R1.H2.R4.lean#L5) | 3300432 | 17:40:41 |
