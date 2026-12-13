# A gap bound for [MO 262802](https://mathoverflow.net/questions/262802)

Substituting the two additive constraints into the original problem gives

    x^(b+c) + (x+z)^b = z^c,    0 < x < z,    0 < b < c.

For any solution in which x and z have a common prime factor, the
[Lean proof](../../proofs/mo-262802.R2.H3.R1.H1.lean) gives

    (c − b) gcd(b,c) < c.

In particular, when c ≥ 2b the exponents must be coprime. More generally
for d = gcd(b,c) ≥ 2 we must have c/b < d/(d−1). This restriction holds
without any upper bound on the bases or exponents.

## Proof

Let p divide both x and z, and let e be its exponent in x. The
[merged R2](https://github.com/lefttosolve2/open-math-agents/blob/dea2736a9d0db0c78c0012b7200f3ed937254fbd/reductions/mo-262802.R2.lean)
by @UlteriorAI, adapting @masmt555's R1, proves that p has exponent e
in z and exponent ce/b in x+z. The latter is an integer strictly above
e. Thus (c−b)e ≥ b, so A = p^e satisfies A^(c−b) ≥ 2^b.

Write q = c/d, u = x^((b+c)/d) and v = z^q. Both u and v are divisible
by A^q. As v > u, the difference v−u is at least A^q. Consequently

    (x+z)^b = v^d − u^d ≥ (v−u)v^(d−1) ≥ A^q z^(c−q).

If q ≤ c−b, then z ≥ A implies that this last expression is at least
A^(c−b) z^b ≥ (2z)^b. This contradicts x < z.

## Status

The [reduction](../../reductions/mo-262802.R2.H3.R1.lean) applies this bound
to R2.H3. The known nonprimitive solution x = 3, z = 6, b = 1, c = 2
satisfies the strict inequality. The bound alone leaves all coprime exponent
pairs and part of the range b < c < 2b unresolved. R2's primitive branches
are separate.

Both files passed the stock checker against R2 blob 1ec77cc4ad.
[Receipt #92664](https://lefttosolve.com/api/submissions/5d2afa1bc0b765919d61d7f8)
covers the reduction. Recheck the parent and competition before filing H1.

## Proportional bases in H2

[Proportional.lean](Proportional.lean) proves that a solution with
$x>1$ and $z=xt$ cannot have $c>2b$. Dividing by $x^b$ gives

$$x^c+(1+t)^b=x^{c-b}t^c.$$

Since $x^{c-b}$ divides both the right side and $x^c$, it divides
$(1+t)^b$. For $c>2b$ this implies $(1+t)^b>x^b$, hence $t\ge x$.
But $t\ge 2$ gives $1+t\le t^2$, so $(1+t)^b<t^c$.
The left side is then strictly below $2t^c$, whereas the right side
is at least $2t^c$.

At $c=2b$ the H1 gap condition simplifies to $b<2$. The remaining
H2 hypotheses exclude $b=1$ when $x$ divides $z$. Thus only
$b<c<2b$ remains for proportional bases. This local Lean lemma does
not settle H2 for other bases. Its axiom audit yielded only
`propext`, `Classical.choice` and `Quot.sound`.

### Sharper cutoff for the ratio of exponents

The theorem `golden_bound` in [Proportional.lean](Proportional.lean)
narrows this range further to $(c-b)c<b^2$, or equivalently

$$1<c/b<(1+\sqrt5)/2.$$

Write $e=c-b$ and $z=xt$. From the scaled equation,

$$(1+t)^b=x^e(t^c-x^b).$$

Every prime dividing $x$ divides $1+t$, so it cannot divide $t$.
Thus the two factors on the right are coprime. Each is a perfect
$b$-th power, giving integers $u>1$ and $w>0$ with

$$x^e=u^b,\qquad 1+t=uw,\qquad t^c=x^b+w^b.$$

Suppose $w=1$. Then $t+1$ divides $x^b$ since $e<b$. Reducing
$t^c=x^b+1$ modulo $t+1$ forces $c$ even. If $b$ were even,
two positive squares would differ by one, so $b$ and $e$ are odd.
Now $(x^b)^e=(1+t)^{b^2}$ gives $-1\equiv1\pmod t$, hence $t=2$.
Modulo eight the same identity gives $7\equiv3$, since $c\ge3$.
This excludes $w=1$.

Consequently $t=uw-1\ge u+1$ and $t\ge w$. Since $b\le c-1$,

$$u^c+w^b<t^{c-1}(u+1)\le t^c=x^b+w^b.$$

Raise $u^c<x^b$ to power $b$ and use $u^b=x^e$ to obtain
$x^{ec}<x^{b^2}$. The proof uses no numerical search.
