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
