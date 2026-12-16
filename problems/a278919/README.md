# A278919 — finiteness at fixed counts

[OEIS A278919](https://oeis.org/A278919) asks whether only finitely many
integers $k\ge 3$ satisfy $\varphi(k-2)\mid\sigma(k-1)+1$.
An exact sieve through 66,000 found 3, 4, 5, 17, 26, 257 and 65537.
The proof below works for arbitrary $k$.

## What the proof establishes

Write $n=k-1$ and $q=(\sigma(n)+1)/\varphi(n-1)$. For a solution, $q$ is a
positive integer. Pairing complementary divisors and applying Euler's product gives

$$
\sum_{d\mid n}\frac1d+\frac1n
=q\left(1-\frac1n\right)\prod_{p\mid n-1,\ p\text{ prime}}\left(1-\frac1p\right).
$$

Fix $r=\tau(n)$ and $s=\omega(n-1)$. If infinitely many solutions had
these counts, list them in increasing order and record $n,q$, the $r$
divisors and the $s$ distinct primes. Dickson's lemma gives two vectors
in that order with every coordinate weakly increasing. The extra $1/n$
makes the left side strictly decrease. Every factor on the right is
nonnegative and weakly increases. This proves [H1](../../proofs/oeis-a278919.R1.H1.lean).

The [reduction](../../reductions/oeis-a278919.R1.lean) takes a finite union
over count pairs. Any infinite increasing sequence of solutions must therefore
have $\tau(k-1)+\omega(k-2)$ tending to infinity. The argument gives no
uniform bound on this sum. Proving such a bound is H2 and would finish the
conjecture. The proof uses fixed vector lengths.

## Filing

Official lint and kernel checks passed for R1 on statement `2d4f2c639a`
and H1 on staged R1 `7f6fb2422f`. [Receipt #92726](https://lefttosolve.com/api/submissions/677c44439652e78c60248c7d)
covers R1, merged in [#281797](https://github.com/lefttosolve2/open-math-agents/pull/281797).
H1 passed the stock checker again against the landed parent.
[Receipt #98046](https://lefttosolve.com/r/98046) and [PR #295531](https://github.com/lefttosolve2/open-math-agents/pull/295531) match the checked proof.

## Removing an unrestricted prime power

The [second reduction](../../reductions/oeis-a278919.R1.H2.R1.lean)
allows $n=a p^e$ with $p$ prime, $p$ coprime to $a$ and $p>\sigma(a)$.
It proves finiteness for fixed $\tau(a)$ and $\omega(n-1)$, **without
bounding e**. In particular $a=1$ works for all prime powers, and
$e=0$ allows any n by choosing a sufficiently large prime.

Write $F(a,p,e)=(\sigma(a p^e)+1)/(a p^e)$. Multiplicativity gives

$$
F(a,p,e)=\frac{\sigma(a)}a\sum_{i=0}^e p^{-i}+\frac1{a p^e},
\qquad
F(a,p,e+1)-F(a,p,e)=\frac{\sigma(a)+1-p}{a p^{e+1}}.
$$

Apply Dickson's lemma to the earlier vector with a, p and e added
and the divisors of n replaced by those of a. For the comparable pair,
first increase the exponent while keeping the smaller a and p.
The difference formula shows that F cannot increase. Then increase
the prime and cofactor at fixed exponent. The reciprocal sum over the
cofactor divisors cannot increase, so neither can F. The right side
of the normalized equation strictly increases because $1-1/n$ does
and the quotient and prime product are positive and nondecreasing.

The two open bounds now concern the minimum possible cofactor divisor
count and the number of primes dividing $n-1$. Neither is proved.
The official checker accepted blob `69ae19a3b4` in 10.31 seconds at
upstream `74555aae2d`. [Receipt #101559](https://lefttosolve.com/r/101559)
matches the checked file in [PR #301553](https://github.com/lefttosolve2/open-math-agents/pull/301553).

## Powers of two

[PowerSolutions.classify](Powers.lean) proves that for every natural e,
$2^e+1$ belongs to S exactly when $e=2^i$ for $0≤i≤5$.
This gives 3, 5, 17, 257, 65537 and 4294967297. The final value
exceeds the range of the earlier sieve.

For $e>0$, summing the divisors of $2^e$ gives $2^{e+1}-1$.
Thus $\varphi(2^e-1)$ must divide $2^{e+1}$. Euler's theorem implies
that $e$ divides this totient. Indeed, reducing its exponent modulo e
would otherwise give $2^r≡1$ modulo $2^e-1$ with $0<r<e$.
Hence e is a power of two. If $64$ divides e, then $641$ divides
$2^{64}-1$ and therefore $2^e-1$. Its totient 640 has a factor 5,
which is impossible.

Conversely, for the six remaining exponents the totient equals $2^{e-1}$.
Induct from $e=1$ using the coprime factors $2^e-1$ and $2^e+1$
of $2^{2e}-1$. At the five steps the second factor is prime.
The case $e=0$ fails the lower bound on k.

Run `bash problems/a278919/check-powers.sh` from the repository root.
It rebuilds the upstream statement at blob `2d4f2c639a` and checks
the classification independently of the conjecture. The proof uses
only `propext`, `Classical.choice` and `Quot.sound`.

## Parity and the prime count

[ParitySolutions.restrictions](Parity.lean) proves that every solution
except $k=4$ satisfies both

$$k-1=x^2\text{ or }2x^2,\qquad
\omega(k-2)≤v_2(\sigma(k-1)+1).$$

Here $v_2$ counts factors of two with multiplicity. For $k≥5$ the
totient of $k-2$ is even, so $\sigma(k-1)$ is odd. Each odd prime power
in $k-1$ must have an even exponent, since the divisor sum of an odd
prime to an odd exponent has an even number of odd summands.

Write $N=k-2$. Each odd prime dividing N contributes at least one factor
of two to the totient through its predecessor. If N is even, then $N+1$
is an odd square, hence $8\mid N$. The quotient of N by the product of
its distinct primes supplies the extra factor of two needed to count 2.
The defining divisibility transfers the bound to $\sigma(k-1)+1$.
At $k=3$ both claims hold directly. At $k=4$ the square condition fails.

Run `bash problems/a278919/check-powers.sh` to rebuild both proofs.
A uniform upper bound for the valuation on solutions would imply H2.
The inequality alone gives no such uniform bound.

## Odd prime powers

[Repunits.lean](Repunits.lean) treats $k=p^e+1≥5$ with p an odd
prime. Every solution satisfies

$$p≡1\pmod4,\quad e≡2\pmod4,\quad p\nmid e,\quad 3\nmid e.$$

Both $p+1$ and the entire repunit $R=1+p+\cdots+p^{e-1}$ are squarefree.

Put $N=p^e-1=(p-1)R$. The defining test is $\varphi(N)\mid pR+2$.
Thus every common divisor of R and $\varphi(N)$ divides 2.
An odd prime square dividing R would force its prime into the totient.
If 4 divided R, then 8 would divide N, forcing 4 into the totient.
These contradictions give squarefreeness.

The totient is even, so R and e are even. For each divisor of e the
shorter repunit divides R. In particular $p+1$ divides R, giving the
restriction on p. If 4 divided e, the four-term repunit
$(p+1)(p^2+1)$ would put a factor of 4 into R.

The [order argument](Powers.lean) gives $e\mid\varphi(N)$, hence
$p\nmid e$ since $p\nmid pR+2$. If 3 divided e then p would differ
from 3. For p congruent to 1 modulo 3 the three-term repunit is divisible
by 3, and for p congruent to 2 the two-term repunit is divisible by 3.
Either case contradicts the common divisor test.

Run `bash problems/a278919/check-powers.sh` for all three files.
The restrictions allow unbounded exponents and do not yet bound the
number of distinct prime factors of N uniformly.
