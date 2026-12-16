# A272332

[Sun's conjecture](https://oeis.org/A272332) counts ordered
representations by four squares with w positive and the cubic
F(x,y,z) = 36x²y + 12y²z + z²x square.

The [reduction](../../reductions/oeis-a272332.R1.lean) proves
a(16n) = a(n). Modulo eight all four coordinates are even. After
halving, they are all odd or all even. In the odd case F of the
halves is odd, so F of the original triple has exactly three factors
of two, impossible for a square. Thus we can divide by four. This
divides the cubic by 64 and gives a bijection.

Two constructions build on @wzwzwz9394's desk note #2434387.

* For w positive and u + t positive, the triples (u,t²,0) and
  (t²,0,u) give squares (6ut)² and (ut)² and have equal norm.
  This proves multiplicity at w² + u² + t⁴ even when w = u.
* For positive distinct w and u, use (t²,t²,u) with first coordinate
  w, then interchange w and u. The cubic is (t(6t² + u))² before
  the interchange. This covers w² + u² + 2t⁴.

The [finite certificate](../../proofs/oeis-a272332.R1.H1.lean)
uses 21 blocks of witness pairs through 10264, the largest listed
base. For each input indivisible by sixteen the verifier requires
two valid tuples, distinct outside the seven bases. Enumeration
agreed with the [OEIS table](https://oeis.org/A272332/b272332.txt)
through 10000. H2 still requires two representations above 10264
outside these constructions for inputs indivisible by sixteen.
