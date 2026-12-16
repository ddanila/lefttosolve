# A286885 requires unbounded third coordinates

For each fixed bound B, infinitely many composites N congruent to 1
modulo 6 admit no representation of the form
```text
N = x² + 3y² + 54z²,     0 ≤ z ≤ B.
```
This concerns the composite input range of the remaining [Left to Solve
reduction](https://lefttosolve.com/p/oeis-a286885). The full problem
allows unrestricted nonnegative coordinates. [OEIS A286885](https://oeis.org/A286885/internal)

Choose distinct primes p₀ through p_B greater than 3 and congruent to
2 modulo 3. There are infinitely many such primes. Given a finite list
including 2, the number obtained by subtracting 1 from three times its
product has a prime factor congruent to 2 modulo 3 outside the list.
The Chinese remainder theorem yields an arithmetic progression with
```text
N ≡ 7 (mod 42)
N ≡ 54j² + pⱼ (mod pⱼ²)    for j = 0, …, B.
```
Every sufficiently large member is composite and congruent to 1
modulo 6. If a representation had z = j, then pⱼ would divide x² + 3y²
exactly once. This contradicts [the Lean-checked binary obstruction](BinaryObstruction.lean).
For a nonzero y modulo pⱼ, the equation x² + 3y² = 0 would make
(x − y)/(2y) a nontrivial cube root of unity, impossible because
3 does not divide pⱼ − 1. Thus pⱼ divides both coordinates and its
square divides the binary value.

With primes 5, 11, 17 and 23, the least positive N in the progression
is 1,974,664,405 and its period is 19,423,531,050. An exact computation
checked the four congruences, binary anisotropy at those primes, and
the representation with (x, y, z) = (37,378, 13,875, 7).
The general Chinese remainder argument is mathematical prose. Lean
checks the binary obstruction used in it.

## No bounded list of rational isometries suffices

[BoundedTransfers.lean](BoundedTransfers.lean) proves a separate obstruction
for [R2.H2](https://github.com/lefttosolve2/open-math-agents/blob/c6e2e5c312f12d4f1b840ea6f9c2a87885c3c5f7/reductions/oeis-a286885.R2.lean).
The reduction is by @William7743. Desk note #691551 by @thehalvo exhibits
a closed orbit for several small reflections at t = 5251 and an escape
with denominator 11. The theorem below allows every rational orthogonal
map with denominator up to an arbitrary bound.

For any B and L there is a squarefree composite t > L congruent to
1 modulo 6, and an integer triple v of squared norm 2t with residue
(1,1,3) modulo 27, such that **every integral image under a rational
isometry of denominator at most B stays exceptional after normalization**.
Here an isometry is an integral linear map A divided by d, with
‖Ay‖² = d²‖y‖² for every integer vector y. The theorem quantifies over
all 1 ≤ d ≤ B simultaneously. Signs and permutations can be included
in A without changing d.

The upstream list contains (1,1,3). H2 asks for some other representation
outside the list. It puts no bound on denominators and requires no
particular relation to the starting triple. The obstruction therefore
leaves H2 open. It also leaves open iteration of a fixed set of maps
when their composite denominators grow without bound.

### Why the residue is trapped

Take the odd part D of B!. It suffices to handle denominator D. Any
smaller positive denominator d ≤ B divides B!, so its numerator can
be rescaled to denominator B!. If the denominator is even, the squared
norm of every numerator output is divisible by four. Three squares
can sum to zero modulo four only when all three coordinates are even.
Halve the map and repeat.

Set e = (1,1,3) and choose v = e + 27Dz. If Av = Dw, then
Ae = D(w − 27Az). Thus w − 27Az is an integral triple of squared
norm 11. Every such triple is a signed permutation of (1,1,3).
Sorting and requiring residues between 0 and 13 forces (1,1,3).
The same argument modulo nine excludes a signed sum divisible by nine.

### Squarefree inputs

Put M = 27·121·D, a = (3+M)/2, u = a + Mn and t = 1 + 2u².
Then v = (1,1,2u) has the required form. The identity
2t = 2 + (3 + M(2n+1))² forces 11 to divide t exactly once.
Also 3 divides u, so t is 1 modulo 6. A prime square dividing t
must have prime base p ≥ 5 coprime to M.

Among 0 ≤ n < N each such square excludes at most 2(⌊N/p²⌋+1)
indices. Indeed two solutions have u values equal or opposite modulo
p², by factoring the difference of squares. Coprimality of M with p
then gives at most two classes of indices. The sum of 2/p² over the
relevant primes is at most 1/2 by telescoping 2/(i−1) − 2/i over
all integers i ≥ 5. All relevant primes are at most CN, for
C = 2(a+M)+1. The total excluded count is therefore at most
N/2 + 2π(CN). Mathlib's Chebyshev bound lets N grow until the
survivors outnumber any prescribed initial segment.

### Reproduce

With Lean 4.33.1 and upstream Mathlib on LEAN_PATH, run from the project root

```bash
scripts/capped.sh lean -j3 -DautoImplicit=false problems/a286885/BoundedTransfers.lean
```

The main theorem is `A286885.bounded_denominators`. Its statement
specifies the residue (1,1,3) directly and is independent of the
upstream conjecture placeholder.
Lean reported only `propext`, `Classical.choice` and `Quot.sound`
for all four audited theorems.
