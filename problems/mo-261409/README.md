# MO 261409 · Two prime-offset families

For [super complementary Bell numbers](https://mathoverflow.net/questions/261409),
put $g=1-\exp X$, $m\ge1$ and $P_n(m)=n![X^n]g^{\circ 2m}$.
For $n>0$ this is $-B(2m-1,n)$ in the Lean statement.
This extends the signed Stirling argument for $p,p+1$ in desk note
#2348943 by @brennanmceachran.

**Claim.** For any prime $p\ge7$, the following conditions imply
$v_p(B(2m-1,n))=v_p(m)$ for every positive integer $m$.

| Index | Condition | Example |
|---|---|---|
| $n=p+4$ | 793 is a quadratic nonresidue modulo $p$ | $1035=1031+4$ |
| $n=p+5$ | 5209 is a quadratic nonresidue modulo $p$ | $1038=1033+5$ |

Both examples have composite $n$ and $n-1$. Each family supplies
infinitely many such examples. Take primes congruent to the indicated
example prime modulo $4\cdot3\cdot5\cdot17\cdot793\cdot5209$
in each family.
Quadratic reciprocity preserves the nonresidue condition and Dirichlet's
theorem gives infinitely many primes. In both cases the odd member
of the consecutive pair needs a fixed divisor. For 1035 it is 3,
and for 1037 it is 17. The other member is even.

## Proof

On exponential coefficients substitution at $g$ acts by
$T_{ij}=(-1)^j S(i,j)$ for Stirling numbers of the second kind.
Write $U=T^2-I$ and start with the column $e_1$ representing $X$.
Since $g\circ g=X+O(X^3)$, applying $U$ raises the order by at least two.
Consequently
$$
P_n(m)=\sum_{j=1}^{\lfloor(n-1)/2\rfloor}
\binom mj (U^j e_1)_n \qquad(n>1).
$$
For $n\le p+5$ the upper limit is strictly below $p$. Divide every
binomial by $m$ **before** reducing modulo $p$, using
$\binom mj/m=(m-1)\cdots(m-j+1)/j!$. This works even if $p\mid m$.

Keep low coordinates $a_i=v_i$ for $0\le i\le6$ and high coordinates
$b_i=v_{p+i}$ for $0\le i\le5$. Write $A_d$ for the signed Stirling
matrix on indices zero through $d$. Modulo $p$, one step sends
$$
(a,b)\longmapsto (A_6a, ((A_6a)_{i+1})_{i=0}^5 - A_5b).
$$
Indeed, cycle the first $p$ labels in a partition of $p+i$ points.
Nonfixed orbits cancel. In a fixed partition the cycled labels form
one unit, possibly joined by fixed labels, or they are all singletons.
In the latter case no fixed label can join any of them, and the $p$
extra blocks reverse the sign. These are exhaustive because the induced
equivalence relation on a prime cycle is trivial or universal.

Squaring this block operator and subtracting the identity gives the
following high coordinates on successive applications to $e_1$.

| $j$ | $p$ | $p+1$ | $p+2$ | $p+3$ | $p+4$ | $p+5$ |
|---|---|---|---|---|---|---|
| 1 | 2 | −1 | −1 | 0 | 3 | 7 |
| 2 | 0 | 0 | −2 | 2 | 27 | 31 |
| 3 | 0 | 0 | 0 | 0 | 28 | 10 |

At step four the whole retained column is zero, so all later terms
vanish. Substitution in the divided binomial expansion gives
$$
6P_{p+4}(m)/m\equiv28m^2-3m-7,\qquad
6P_{p+5}(m)/m\equiv10m^2+63m-31\pmod p.
$$
The discriminants are 793 and 5209. Under the respective hypotheses
the quotient is a unit, proving the claim.

Run `scripts/capped.sh python3 problems/mo-261409/check.py` to reproduce
the table, check the examples and compare against 600 independent
coefficients from differentiating the exponential series. This argument
leaves other degrees unresolved, including the general Wilf case $m=1$.
