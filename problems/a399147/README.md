# A399147 midpoint-aligned polygons

For a fixed pair of polygons with m < n, the number of proper
side crossings is twice m minus twice the number of shared
vertices. This counts events for the pair, which are distinct
within the pair. [OEIS A399147](https://oeis.org/A399147)

Represent angles in turns. The m-gon vertices have angles
`(2j+1)/(2m)`, and the n-gon vertices have angles
`(2i+1)/(2n)`. The short arc between successive m-gon vertices
has length 1/m, and its complementary arc has length 1 − 1/m.
Both lengths exceed 1/n, so each open arc contains an n-gon
vertex. The n-gon vertices in either arc form one consecutive
run around the circle.

A proper crossing with the m-gon side occurs exactly when an
n-gon side has one endpoint in each open arc, by the alternating
endpoints criterion for chords. At each arc boundary there is
one such crossing unless the boundary is itself an n-gon vertex.
A shared vertex therefore removes one crossing from each of its
two incident m-gon sides. Summing over sides gives the formula.

Let g = gcd(m,n), m = gM and n = gN. Common vertex angles are
the solutions of `N(2j+1) = M(2i+1)`. Since M and N are coprime,
both must be odd, and then the odd numerators are M and N times
the same odd integer in the range 1 through 2g−1. There are
exactly g such angles. Both reduced factors are odd precisely
when the 2-adic valuations of m and n coincide.

Run `python3 check_pairs.py b399147.txt` with the [OEIS b-file](https://oeis.org/A399147/b399147.txt).
The script checks the pair formula by exact endpoint comparisons
through 37 sides and matches all 998 published rows by summing
the pair counts. The symbolic counting argument does not exclude
three polygons meeting at one point. The no-triple-crossing
conjecture is still needed to turn those pairwise counts into
counts of distinct points for arbitrary n.
