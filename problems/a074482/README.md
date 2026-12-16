# Periodic quotient changes force a constant increment

This paper argument applies to both [A074482](https://oeis.org/A074482)
and [A074483](https://oeis.org/A074483). For fixed $n$, put $t=k+n$,
$v_t=b(n,k)$ in the Lean argument order, and $q_t=\lfloor v_t/t\rfloor$.
Starting from $v_{n+1}=1$, the rule is
$$v_{t+1}=2v_t-tq_t.$$

**Claim.** The increments are eventually constant if and only if
$\delta_t=q_{t+1}-q_t$ is eventually periodic. In particular a repeating
pattern of quotient changes cannot give a quadratic counterexample.

Constant increments make $v_t$ eventually affine, so the floor of
$v_t/t$ is eventually constant. Conversely suppose the changes repeat
with period $P$ on a tail. We work entirely on that tail. Write $A$
for their period average. Then $q_t=At+O(1)$ and $0\le A\le1/2$,
since the increments are nonnegative and at most $t-1$.

## Recovering the state from the changes

Iterating the rule backwards gives
$$
v_t=\sum_{i\ge0}\frac{(t+i)q_{t+i}}{2^{i+1}}
    =(t+1)(q_t+e_t)+f_t,
$$
where
$$
e_t=\sum_{j\ge1}\frac{\delta_{t+j-1}}{2^j},
\qquad f_t=\sum_{j\ge1}\frac{j\delta_{t+j-1}}{2^j}
          =\sum_{i\ge0}\frac{e_{t+i}}{2^i}.
$$
The discarded term vanishes by quadratic growth, and absolute convergence
permits collecting the coefficient of each change. Indeed the coefficient
of $\delta_{t+j-1}$ in $v_t$ is $(t+j+1)/2^j$.

Both $e,f$ are periodic, and the average of $e$ is $A$. Taking the limit
of $(v_t-tq_t)/t$ along each phase gives
$$-A\le e_t\le 1-A.$$
If $A=0$, all $e_t$ vanish by their average, so $f_t=0$ and
$\delta_t=2e_t-e_{t+1}=0$. This gives $v_t=(t+1)q_t$ with constant
$q_t$, as required.

## Why positive drift is impossible

Suppose $A>0$. Each $e_t$ is rational with denominator dividing $2^P-1$.
Since $e_{t+1}=2e_t-\delta_t$, their reduced denominators are the same
odd number $d$. For $d=1$ the only integer in the interval above is zero,
contradicting the positive average. Otherwise put $h=\operatorname{ord}_d(2)$.
Then $2\le h\le\varphi(d)<d$, and the fractional parts of $e_t$ repeat
with least period $h$.

If the actual values repeat with period $h$, so does $f$. Subtract
the integer quantities $v_t-(t+1)q_t$ at times $t+h$ and $t$ to see that
$h e_t$ is integral, impossible since $0<h<d$.

The only remaining ambiguity is between the two endpoints $-A$ and
$1-A$. They have the same fractional part, which occurs in just one
phase modulo $h$. Fix a time $t$ in that phase. All terms of
$f_{t+rh}-e_{t+rh}$, for integers $r\ge0$, are independent of $r$
except those at positive offsets divisible by $h$. At each such offset
the two possible values of $e$ differ by one. Hence all these sums lie
in a single real interval of length at most
$$\sum_{j\ge1}2^{-jh}=\frac1{2^h-1}\le\frac13.$$

But $v_s=(s+1)q_s+(s+2)e_s+(f_s-e_s)$ implies that at $s=t+rh$
the sums are congruent modulo one to $-(t+rh+2)e_t$. These residues
form a translate of the equally spaced subgroup of order
$d/\gcd(d,h)>1$. Any arc containing them has length at least $1/2$.
This contradicts the interval bound.

## Check and remaining question

Run `scripts/capped.sh python3 problems/a074482/check.py` to check the
necessary conditions for periods through 12 by exact integer arithmetic.
The alphabet is exhaustive since $q_t\le t$ and
$v_{t+1}=tq_t+2(v_t\bmod t)$ imply $-1\le\delta_t\le1$.
Only the zero word survives. The general proof above does not rely on
the computation. The unresolved step is to exclude aperiodic changes
from the specified initial state.
