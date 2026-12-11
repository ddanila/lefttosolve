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
