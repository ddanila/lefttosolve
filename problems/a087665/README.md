# A087665 R2.H2

The parent at blob `e12e0770fcaf` asks whether every numerator
`n ≡ 45 (mod 144)` reaches an integer when starting from `n/4`
and repeatedly multiplying by the floor. The parent proves that
every even numerator at least 8 eventually reaches an integer.

Write the numerator map as `F(n)=n floor(n/4)`. On a branch
`n=4q+r`, with r equal to 1 or 3, its value is
`P_r(q)=q(4q+r)`. For every j, this polynomial permutes the
residues modulo `2^j`: the difference at q and q' is
`(q−q')(4(q+q')+r)`, with the second factor odd.

Consequently any prescribed word of k odd branch residues occurs
on exactly one residue class modulo `4^k`. Induct on k. The suffix
specifies one residue of F(n) modulo `4^(k−1)`. The permutation
property gives exactly one residue of q modulo that modulus, and
the first branch r then specifies n modulo `4^k`. The words are
disjoint, so the set that stays odd for its first k states has
natural density `2^(−k)`.

For the target progression the first two residues are 1 and 3:
n is 13 modulo 16 and F(n) is 3 modulo 4. For k at least 2,
exactly `2^(k−2)` of the words extend this prefix. Intersect each
of their residue classes with `n ≡ 0 (mod 9)` by the Chinese
remainder theorem. The relative density inside the target
progression that avoids even numerators for its first k states
is therefore exactly `2^(2−k)`. Thus almost every start in the
progression reaches an integer. The exact leaf still requires
ruling out every exceptional positive integer. The odd fixed
point 5 shows why a general density argument alone cannot
exclude exceptional integers.
