# A300791

[Sun's conjecture](https://oeis.org/A300791) counts quadruples of norm n
with positive last coordinate, at least one square among the first three
coordinates, and square weighted norm (12x)² + (15y)² + (20z)².

The [reduction](../../reductions/oeis-a300791.R1.lean) proves a(16n) = a(n).
All coordinates are even by reduction modulo eight. At least one of
the first three is then an even square, hence divisible by four.
Halving gives a sum divisible by four with at least one even coordinate,
so all four halved coordinates are even. Dividing the original tuple
by four preserves both square tests and positivity of the last entry.

For any positive t and w, multiply each triple below by t and append w.
The zero ensures the square-coordinate test. The two distinct resulting
tuples both represent ct²+w².

| c | First triple | Second triple | Weighted square roots before scaling |
| --- | --- | --- | --- |
| 1 | (1,0,0) | (0,1,0) | 12, 15 |
| 65 | (4,0,7) | (7,0,4) | 148, 116 |
| 481 | (15,16,0) | (20,0,9) | 300, 300 |
| 1073 | (0,32,7) | (17,0,28) | 500, 596 |
| 1105 | (9,32,0) | (33,0,4) | 492, 404 |

The [finite proof](../../proofs/oeis-a300791.R1.H1.lean) checks witnesses
at all 717 positive inputs through 764 indivisible by 16. The enumeration
agreed with the [OEIS table](https://oeis.org/A300791/b300791.txt).
Above 764 we still need two representations outside the five families
on inputs indivisible by 16. In particular, inputs congruent to 7 modulo
8 require all four coordinates nonzero.
