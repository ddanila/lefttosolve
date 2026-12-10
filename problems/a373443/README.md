# A373443 practical numbers plus hexagonal numbers

The exact R1.H2.R1 parent separates the exceptions for which
8n+1 is a nonsquare modulo 9. The following argument applies
to all residues and bounds the number of exceptions.

Let m be the largest power of two with `2m²≤n`, for n≥2.
Then `2m²≤n<8m²`. The polynomial `H(k)=k(2k−1)`
permutes the residues modulo m. Indeed
`H(k)−H(l)=(k−l)(2(k+l)−1)` and the second factor is
odd. Choose the unique k in `[0,m−1]` with `H(k)≡n`
modulo m. Since `H(k)<2m²≤n`, write
`n−H(k)=m u` with `1 ≤ u < 8m`.

The power of two m is practical and has divisor sum
`2m−1`. The multiplier lemma in the upstream parent
shows that multiplying a practical number d by any
positive integer at most `σ(d)+1` preserves practicality.
Thus if all prime factors of u are at most 2m, multiply
them in one at a time, using `σ(d)≥σ(m)` at each step.
If u is even, use the practical base 2m and the single
multiplier `u/2<4m=σ(2m)+1`. Consequently a failure
requires u odd with a prime factor p>2m. The quotient
u/p is odd and strictly less than 4, so u is either p
or 3p.

For each fixed m the map `n ↦ (k,u)` is injective.
There are at most m choices of k and at most
`π(8m)+π(8m/3)` exceptional quotients. The elementary
prime-counting bound `π(x)=O(x/log x)` bounds the
exception count in this shell by `O(m²/log m)`.
Summing over powers of two with `2m²≤X` gives
`O(X/log X)` possible exceptions up to X. In particular
the represented integers have natural density one.
The exact H1 leaf requires excluding each exceptional
integer above 1332329 in its residue classes.

There is one further restriction in a shell with m even.
If `H(k+m)<n`, the quotient at that next root is
`u−(4k+2m−1)`. For an odd u this is a positive even
integer below 8m, and the same argument with base 2m
gives a representation. Any exception therefore has
`n≤H(k+m)`.

The multiplier argument uses
`OMA.R_oeis_a373443_R1_H2_R1.A373443Bridge.pracMul`
and `twoPrac` in the exact upstream parent.
