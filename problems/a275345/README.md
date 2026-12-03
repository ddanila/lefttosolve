# A275345 spectral-radius screen

For a nonempty signature \(e=(e_1,\ldots,e_s)\), write \(d=\sum e_i\).
Index the divisor block by exponent vectors, with minimum and maximum
first and last. The original divisor block is \(I+N\), where \(N\)
records strict divisibility. The modified last column adds
\((u_{\min}-u_{\max})u_{\max}^{T}\), with \(u\) denoting basis vectors.
The determinant lemma, expanded using the finite geometric series
for the inverse of \(tI-N\), gives the polynomial in \(t=\lambda-1\)
up to a power of \(t\):

\[
 P_e(t)=t^{d+1}+t^d-\sum_{j=1}^d c_j t^{d-j},\qquad
 c_j=\sum_{i=1}^j(-1)^{j-i}\binom ji\prod_{v=1}^s\binom{e_v+i-1}{i-1}.
\]

Here \(c_j\) counts length-\(j\) strict chains from the minimum to the
maximum. The formula is inclusion–exclusion on empty increments.
The divisor-block graph is strongly connected because each vertex lies
on a path from the minimum to the maximum, and the changed column
connects the maximum to the minimum. Its Perron root is one plus the
unique positive root of \(P_e\).

Direct chain enumeration agreed with the formula through exponent
total five. Exact integer Horner evaluation and dyadic bisection
separated the positive roots for all 271 signatures through total
exponent twelve, using intervals of width \(2^{-64}\). Sample radii
matched the [OEIS values](https://oeis.org/A275345). No uniform proof of
root separation was found. [Open batch PR #176424](https://github.com/lefttosolve2/open-math-agents/pull/176424)
already proposes a separate reduction and three associated proofs.
