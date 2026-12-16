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

## Excluding square multiples with a modular root of −5

The [other branch](https://lefttosolve.com/p/oeis-a273826.R1.H2.R1.H1)
assumes no representation has zero cross term. The
[reduction](../../reductions/oeis-a273826.R1.H2.R1.H1.R1.lean) rules out
every positive n = g²m where m ≡ 3 mod 4 and r² ≡ −5 mod m.

The [lattice proof](../../proofs/oeis-a273826.R1.H2.R1.H1.R1.H1.lean)
maps the grid from 0 to ⌊√m⌋ in each coordinate to i − rj modulo m.
There are more points than residues. Subtract two points with the
same image to obtain 0 < a² + 5b² = km < 6m. The upper bound is
strict because m cannot be a square. Modulo four this excludes
k = 1 and 5, and k = 4 would force both coordinates even, giving
the same contradiction after halving.

If k = 3 choose t = ±b with a ≡ t mod 3 and write a = 3v + t.
Then (v + 2t)² + 5v² = 2m. Thus in either remaining case we have
u² + 5v² = 2m with u and v nonnegative after taking absolute values.
For s = (u+v)/2 the tuple g(s,v,−v,s−v) has norm n and cross term
zero. For example, m = 7 admits r = 3, giving (2,1,−1,1) at g = 1.

The remaining step concerns inputs with no zero cross term outside
this family. The construction alone makes no uniqueness claim.
