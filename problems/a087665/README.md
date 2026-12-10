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

## Bounds on exceptional starts and hitting times

The residue count also bounds the number of possible exceptions
up to X by `O(sqrt(X))`. Choose k so that `4^k ≤ X < 4^(k+1)`.
Every exception lies in one of the `2^(k−2)` surviving residue
classes modulo `9·4^k`. Each class contains at most one start up
to X since `X < 4·4^k < 9·4^k`.

There is a separate exact density for the time to reach an
integer. For an even numerator m greater than 6, put
`e=v₂(m−6)`. If e=1 then m is already divisible by 4. For
e≥2 write `m=6+4u`; then `F(m)−6=2u(5+2u)`, so e drops
by exactly one. The integer is reached after exactly e−1 more
steps. All numerators on the target progression start at least
45 and increase, so m=6 cannot occur.

After the two forced odd branches, the second iterate is
uniform modulo every power of 2 in relative natural density.
Indeed, for each residue modulo `2^j`, the two branch
permutations give one inverse residue modulo `16·2^j`, and
the modulus 9 is independent by the Chinese remainder theorem.
More generally, prescribing j odd branches from that point
costs a factor `4^(−j)` per word and leaves the next iterate
uniform modulo each power of 2.

For L≥1 consider the L states with indices 2 through L+1,
inclusive. The density of starts with no integer in these
states is `(L+2)/2^(L+1)`. The all-odd case contributes
`2^(−L)`. If the first even state follows j odd states,
where `0 ≤ j < L`, the target time is missed precisely when
`v₂(m−6) ≥ L−j+1`. Its density, including the j preceding
odd states, is `2^(−j) · 2^(−(L−j+1)) = 2^(−L−1)`.
Sum over j. This counts both odd survivors and half-integer
states without making an assumption about independence of
integer iterates.

## Restrictions on an infinite odd trajectory

Any such trajectory from the target progression must have a
branch word that is not eventually periodic. If the word became
periodic of period d from index i, then the numerators at i and
i+d would have identical odd prefixes of every length k. The
inverse-residue argument forces them to agree modulo `4^k` for
every k, so the two integers are equal. But every step strictly
increases a numerator of at least 45.

In particular both branches occur infinitely often. There is an
exact valuation restriction: when 9 divides n, the branch with
r=1 leaves `v₃(n)` unchanged, and the branch with r=3 increases
it by one. Indeed `F(n)=n(n−r)/4`, and the two factors n−1
and n−3 have 3-adic valuations zero and one, respectively.
Thus any infinite odd trajectory approaches zero 3-adically,
with the valuation at index i equal to its initial valuation
plus the number of branch-3 steps taken.

The length of a run of one branch is also bounded directly.
For a fixed r in {1,3}, the integer r+4 is a fixed point of
that branch, and
`F(n)−(r+4)=(n−(r+4))(n+4)/4` whenever n is in the branch.
Since n+4 is odd, each such step subtracts two from the
2-adic valuation of the distance to the fixed point. Hence
a run of length j beginning at n greater than 7 requires
`4^j | n−(r+4)`. These restrictions leave aperiodic branch
words with infinitely many occurrences of both residues.
