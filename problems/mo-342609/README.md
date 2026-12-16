# A unique candidate power of two for MO 342609

The two equations in the [original question](https://mathoverflow.net/questions/342609)
coincide for $N=2R-1$. Follow [upstream R2](https://github.com/lefttosolve2/open-math-agents/blob/3360c7e7a65e92b92666c4a756f54eaea3e24d8e/reductions/mo-342609.R2.lean)
and suppose there is an odd solution $n$. Write $Rn=2^a u$ with $u$ odd,
$Q=2^{a+1}$, $S=\sigma(u)$ and $D=S-u-\varphi(u)$. Then $n\mid u$ and

$$n+\varphi(n)=S-QD.$$

For $n=u$ this requires $D=0$, since $Q>1$. For a proper divisor
choose a prime $p\mid u/n$. Then $p\ge3$, $n\le u/3$ and
$\varphi(n)\le\varphi(u/p)\le\varphi(u)/2$ by the prime power formula.
In particular $n+\varphi(n)<(u+\varphi(u))/2$. Subtracting $u+\varphi(u)$
from the displayed equation shows $D>0$. Thus $0<S-QD<S/2$, or

$$Q<S/D<2Q.$$

This leaves **at most one** power of two, even for the separate case
$n=1$. If $S/D$ itself is a power of two there is no proper solution.

## Reproducing the square search

For odd $n>1$ the left side is odd and $Q$ is even. Hence $S$ is odd,
forcing every exponent in odd $u$ to be even. [search.cpp](search.cpp)
factors the odd square root and tests the diagonal first. For positive
$D$ it takes the largest power of two strictly below $S/D$, rejecting
1. The target cannot exceed twice the largest proper divisor. Dividing
out prime factors enumerates all possible $n$ and only decreases
$n+\varphi(n)$, which justifies pruning.

From the repository root run

```sh
g++ -std=c++17 -O3 -Wall -Wextra problems/mo-342609/search.cpp -o /tmp/mo342609
scripts/capped.sh /tmp/mo342609 50000000
```

Both the exhaustive power loop and the single-candidate version tested
1,848,957 pairs after pruning and found no hits. For every odd root from
3 through 201 the divisor recursion also agreed with direct enumeration
for every target from 1 through twice the square, using gcd counts for
totients. This excludes odd $n>1$ computationally for $u\le 50{,}000{,}000^2$.
The program omits $n=1$. There is no bound here on the odd kernel in
general, and the diagonal still requires ruling out $S=u+\varphi(u)$.
