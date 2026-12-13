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
