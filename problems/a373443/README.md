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
The remaining leaf `R1.H2.R1.H1` requires excluding
exceptions above 1332329 with `8n+1` nonsquare modulo 9.
The upstream proof at `R1.H1` establishes that 1332329
itself is exceptional. The upstream proof at `R1.H2.R1.H2`
handles squares modulo 9 that fail to lift to 243, and
the parent reduction handles squares modulo 243.

There is one further restriction in a shell with m even.
If `H(k+m)<n`, the quotient at that next root is
`u−(4k+2m−1)`. For an odd u this is a positive even
integer below 8m, and the same argument with base 2m
gives a representation. Any exception therefore has
`n≤H(k+m)`, and hence `u≤4k+2m−1<6m`. This rules
out `u=3p` with `p>2m`, leaving only `u=p`.

## A second power-of-two scale

For `m≥2` put `h=m/2`. The other index in `[0,m−1]`
congruent to k modulo h is `k′=k+εh`, where `ε=1`
if `k<h` and `ε=−1` otherwise. Its residual is
`n−H(k′)=hv`, with

```
v = 2u − ε(4k+2εh−1).
```

Here v is odd and `0<v<16m`, since `0≤H(k′)<2m²≤n`.
For an exception, v must have a prime factor `p′>2h=m`,
by the same practical multiplier argument at base h.
Thus `v=cp′` for an odd `c<16`. At fixed m, ε and c,
the pair of primes `(p,p′)` determines u and v, then k
by the displayed equation, and finally n. The shell
therefore has at most `16π(6m)π(16m)` exceptions,
which is `O(m²/(log m)²)`.

Summing over the powers of two gives
`O(X/(log X)²)` exceptions up to X. The shells with
`m≤X^(1/4)` contribute `O(X^(1/2))` by their sizes,
and the larger shells have `log m≥(log X)/4` and
`Σm²=O(X)`.

For an exact cutoff, one route is to use more hexagonal
indices congruent to k at smaller powers of two and force
at least one residual to be practical. Counting simultaneous
prime conditions leaves open whether any exceptions persist
above the required cutoff.

## Eventual coverage from one odd prime

Fix an odd prime q. Every sufficiently large n for which
`8n+1` is a nonzero square modulo q has a representation.
The threshold here may depend on q.

Choose a real `δ` with `0<δ<2/(q−1)`. For sufficiently
large a and b, `d=2^b q^a` is practical and
`σ(d)≥(2+δ)d`. Indeed, start with the practical base
`2^b` with `q≤2^(b+1)` and multiply by q repeatedly.
The divisor sum ratio is
`(2−2^(−b))(1+1/q+⋯+1/q^a)`, which tends to `2q/(q−1)`
as both exponents grow.

For all sufficiently large n we can choose such a and b with
`sqrt(n/(2+δ))≤d≤sqrt(n/2)`. To see this, take logarithms
to base 2. The resulting interval for `b+a log₂(q)` has
fixed positive length. Since `log₂(q)` is irrational,
a finite set of exponents a above any prescribed lower
bound has fractional parts dense enough to hit every
interval of that length modulo 1. Choose one of these a
and translate by an integer b. As the interval moves to
the right, b eventually exceeds its prescribed lower bound.

The square root of `8n+1` lifts from q to `q^a`, since
the derivative of the square at a nonzero root is invertible
modulo q. Thus `(4k−1)^2=8H(k)+1` gives a root of
`H(k)≡n` modulo `q^a`. Combine it with the unique root
modulo `2^b` and take `0≤k<d`. Then `H(k)<2d²≤n` and
`(n−H(k))/d≤n/d≤(2+δ)d≤σ(d)`, so the multiplier lemma
makes the positive residual practical.

This gives eventual coverage on full residue classes and
a necessary condition on any unbounded sequence of
exceptions. For each fixed finite set of odd primes, once
n is sufficiently large, an exception must avoid being a
nonzero square at every prime in that set. To reach the
exact cutoff by this route requires uniform control of a
suitable modulus and its size as n varies.

## Explicit coverage in four remaining classes modulo 45

If `n≡4 or 7 (mod 9)` and `n≡0 or 1 (mod 5)`, then
every `n≥1175812` has a representation. The first
condition gives `n≡1 (mod 3)` and hence a root `k=1`
modulo 3. The second gives a nonzero square discriminant
modulo 5 and hence a root modulo every power of 5.

For `d=2^b·3·5^a` with `b≥2`, the multiplier lemma
makes d practical by adjoining 3 and then a copies of 5.
The Chinese remainder theorem gives `0≤k<d` with
`H(k)≡n (mod d)`. Consequently `[2d²,dσ(d)]` is an
interval of representations in these residue classes.
The following four intervals cover `[46080000,184320000]`.

| d | (b,a) | 2d² | dσ(d) |
| ---: | :---: | ---: | ---: |
| 4800 | (6,2) | 46080000 | 75590400 |
| 6000 | (4,3) | 72000000 | 116064000 |
| 7500 | (2,4) | 112500000 | 164010000 |
| 7680 | (9,1) | 117964800 | 188559360 |

Replacing d by `2^e d` multiplies the lower endpoint by
`4^e` and the upper endpoint by at least `4^e`, since
the divisor sum ratio increases with the exponent of 2.
The dilated intervals therefore cover all `n≥46080000`.

For the prefix, both roots modulo `5^a` lift and are
distinct. Combine each with the same roots modulo 3 and
`2^b`. This gives two distinct indices in `[0,d−1]`
congruent modulo `s=3·2^b`. The smaller index is at
most `K=d−s−1`. Thus the full interval
`[H(K)+1,d(σ(d)+1)]` is covered in the four classes.

| d | (b,a) | K | H(K)+1 | d(σ(d)+1) |
| ---: | :---: | ---: | ---: | ---: |
| 960 | (6,1) | 767 | 1175812 | 2927040 |
| 1200 | (4,2) | 1151 | 2648452 | 4614000 |
| 1500 | (2,3) | 1487 | 4420852 | 6553500 |
| 1920 | (7,1) | 1535 | 4710916 | 11752320 |
| 2400 | (5,2) | 2303 | 10605316 | 18751200 |
| 3000 | (3,3) | 2975 | 17698276 | 28083000 |
| 3840 | (8,1) | 3071 | 18859012 | 47097600 |

These seven intervals overlap and reach the start of the
dilating intervals. In particular, they cover the four
classes throughout the range of the exact leaf. The
other nonsquare classes modulo 9 still need coverage.

The multiplier argument uses
`OMA.R_oeis_a373443_R1_H2_R1.A373443Bridge.pracMul`
and `twoPrac` in the exact upstream parent.
