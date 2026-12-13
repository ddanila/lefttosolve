# A070993 — Collatz trajectories reaching the next integer

[OEIS A070993](https://oeis.org/A070993) asks whether only finitely many
positive starts $n$ reach $n+1$. The Lean map continues past 1, adding
$1\to4\to2$ to the listed examples. A check of the first 500 steps for
each start through 10,000 reproduced the 37 listed starts plus 1.
For instance 7287 reaches 7288 after 119 steps, 46 of them odd.

## Bounds for all paths

Let $y$ be the current value after $b$ odd steps and $e$ even steps,
counting the inputs of the steps. Put $B=3^b$, $C=2^b$ and $E=2^e$.
The [Lean proof](../../proofs/oeis-a070993.R1.H1.lean) maintains

$$
B(n+1)\le Ey+C,\qquad CE(y+2)\le CBn+2EB.
$$

At an odd endpoint we have the stronger $CE(y+1)\le CBn+EB$ and
$C\le E$, since the preceding step, if present, was a halving.
These are exactly the estimates needed to take the next odd step.
The induction uses no assumption about convergence to 1.

When $y=n+1$ and $B>E$, the first inequality gives
$(B-E)(n+1)\le C$. Equality $B=E$ would force both powers to be 1
by parity, contradicting the second inequality. For $E>B$ we have

$$
Cn\le (2B-3C)\frac{E}{E-B}\le (2B-3C)(B+1)\le 2B^2.
$$

Thus every hit satisfies $n\le 2(9/2)^b$. This gives an explicit
cutoff for any fixed budget of odd steps, even allowing arbitrarily many
halvings. The [reduction](../../reductions/oeis-a070993.R1.lean) leaves
the uniform bound open. Only one hit per successful start needs to satisfy
that bound. A finite set of starts would conversely give such a bound by
taking the maximum odd count among first hits, so H2 is equivalent to the
original conjecture.

## Filing

Official lint and kernel checks accepted R1 on statement `f8f75ce8ce`
and H1 on the staged reduction `de017a4473`. [Receipt #92838](https://lefttosolve.com/api/submissions/5834e0642420dc7554e1c1d7)
covers R1. Verify the merged parent and competition before filing H1.
