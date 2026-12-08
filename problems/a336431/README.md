# A336431 practical-number representations

## One witness in intervals from a quinary base

Write $Q=5^b$ and $B=4Q$. For any integer $n$, take the even and
odd solutions of $h(k)\equiv n\bmod B$ centered in $[-B,B)$,
using the mixed lift in [GapFactorization.lean](GapFactorization.lean).
Their indices agree modulo $Q$: the difference identity has
$5(k+\ell)-3$ coprime to five. They are distinct because their
parities differ.

The distance between these two indices is a multiple of $Q$ and
lies in $[Q,2B-Q]$. If they have opposite signs, the distance is
the sum of their absolute values. If they have the same sign,
the smaller absolute value is at most $B-Q$. In either case
one index has absolute value at most $B-Q/2=7Q/2$. Consequently
its offset is bounded by
\[
h(k)\le \frac{245Q^2+42Q}{8}.
\]

The base $B$ is practical by the ordered prime-factor criterion
and has $\sigma(B)+1=(35Q-3)/4$. Every positive $Bq$ with
$q\le \sigma(B)+1$ is practical by the practical multiplication
bound. Thus every integer in the interval
\[
\frac{245Q^2+42Q}{8}<n\le35Q^2-3Q
\]
has a representation with one of the two centered indices.
The lower bound makes $n-h(k)$ positive, and the upper bound
makes $(n-h(k))/B\le \sigma(B)+1$.

These intervals certify one witness and leave gaps between
successive powers of five.
