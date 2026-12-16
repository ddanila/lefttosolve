# A273826

[Sun's conjecture](https://oeis.org/A273826) counts representations by
four squares with xy + yz + zw a fourth power. The
[parent step](https://lefttosolve.com/p/oeis-a273826.R1.H2.R1.H2)
asks about uniqueness above 10000 when n is a square or a value of
u² + 2v².

## Restricting the squarefree part

The [reduction](../../reductions/oeis-a273826.R1.H2.R1.H2.R1.lean)
and [factorization proof](../../proofs/oeis-a273826.R1.H2.R1.H2.R1.H1.lean)
show that uniqueness on this branch requires n to have one of the
forms g², 2g², pg² or 2pg² with p prime. Both proofs are uniform in n.

Write N(u,v) = u² + 2v². For positive b,c,d,e the product
N(b,c)N(d,e) equals both N(bd − 2ce, be + cd) and
N(bd + 2ce, be − cd). The second coordinates differ in absolute value.
For N(s,t) take (|t|, |s|, −|t|, 0), whose cross term vanishes.
If t vanishes, use (|s|, 0, 0, 0) instead. The third coordinates
distinguish the two tuples. For example, 33 = 3 × 11 gives
(4, 1, −4, 0) and (2, 5, −2, 0).

## Why a factorization exists

Induct on N(x,y). For even x, remove a factor of two by passing to
N(y,x/2). Common prime factors of x and y contribute a square.
Otherwise choose an odd prime p dividing N(x,y) with p not dividing y.
In the lattice of pairs (a,b) satisfying
ay − bx ≡ ax + 2by ≡ 0 modulo p, take a nonzero vector minimizing N.
Rounding both coordinates of a quotient in ℤ[√−2] leaves a remainder
of norm at most three quarters of the divisor norm. The remainder
lies in the lattice, so it must vanish.

The minimal vector therefore divides (p,0) and (x,y). Its norm
divides p². Norm 1 and norm p² would both force p to divide y.
The norm is thus p. If either coordinate of the quotient of (x,y)
vanishes, the original norm is a prime times a square or twice that.
Otherwise both factors have positive coordinates after taking absolute
values, and the two witnesses above apply.

The remaining step H2 must rule out unlisted singletons among the
four shapes. The separate branch without a zero cross term remains open.
