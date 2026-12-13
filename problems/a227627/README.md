# A227627 — isolating new Fibonacci factors

[OEIS A227627](https://oeis.org/A227627) conjectures infinitely many prime
values of $T(k)=F_{5k}/(5F_k)$. Call a divisor of $F_{5k}$ new if it is
coprime to every $F_i$ with $0<i<5k$. This includes 1.

## Exact characterization

For $k>1$ the new divisors are exactly the divisors of $T(k)$ **if and
only if** $k$ is prime or a power of five. The [Lean proof](../../proofs/oeis-a227627.R1.H1.lean)
builds on @Chihiro-g's quintuple formula and index argument in A227627
desk note #141367.

Cassini's identity gives

$$T(k)=1+5F_k^2 F_{k-1} F_{k+1}.$$

Consequently $T(k)$ is coprime to $5F_k$. Every new divisor divides
$T(k)$ because 5 and $F_k$ already occur at indices 5 and $k$.
For prime or power-of-five indices, every proper divisor of $5k$ divides
5 or $k$. By strong divisibility, every prime shared by $F_{5k}$ and an
earlier Fibonacci number therefore divides $5F_k$.

Conversely, any other index is $k=dr$ with $d>1$ and $r$ prime other
than five. Then $T(d)>1$ divides both $T(k)$ and the earlier $F_{5d}$.
For example $T(6)=20801$ contains $T(2)=11$, already present in $F_{10}$.
The coprimality criterion was also checked numerically for $2≤k≤80$.

## Remaining question

The [reduction](../../reductions/oeis-a227627.R1.lean) asks in H2 whether
infinitely many indices of the indicated forms have exactly one new
divisor greater than one. Counting divisors distinguishes a new prime
from a higher power of that prime. Infinitude remains open.
