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

## Excluding triple crossings

Use Theorem 4 of [Poonen and Rubinstein](https://math.mit.edu/~poonen/papers/ngon.pdf).
It classifies the six positive rational arc gaps of three
concurrent chords with pairwise distinct endpoints. The alternating
triples of gaps are its U,V,W and X,Y,Z, up to permutation of each
triple and exchange of the two triples.

The three minor arcs have lengths 1/m, 1/n, and 1/k for distinct
integers at least 3. Their total is at most 47/60, so a cut outside
all three gives linear intervals. Proper crossing implies that
every two intervals overlap and neither contains the other. Thus
the left endpoints appear in the same order as the right
endpoints, and the third left endpoint lies before the first right
endpoint. The span from the first left endpoint to the last right
endpoint has length less than 7/12. Indeed it is the union of the
first and last intervals, which overlap, and their lengths sum to
at most 1/3 + 1/4. The exterior gap exceeds 5/12. Every other gap
lies inside at least one interval, so is at most 1/3.

The trivial solutions of Theorem 4 repeat each gap value in the
two alternating triples. They cannot have a unique gap above 1/3.
For the other cases, put the exterior gap last and consider every
ordering of the alternating triples. The three minor arc lengths
are the consecutive sums of three gaps starting at positions
0, 1, and 2. They must be reciprocals of distinct integers.

The four parametric families can be checked by rational arithmetic.
First bound the parameter by requiring all gaps to be nonnegative,
the exterior gap to be at least 5/12, and the three minor arc
lengths to be at most 1/3. Each surviving parameter interval has
a nonconstant minor arc length with a strictly positive minimum.
Enumerating the reciprocal integers up to the inverse of that
minimum determines every candidate parameter. After reinstating
the strict inequalities and testing all three lengths, no family
has a candidate.

The 65 sporadic rows leave only a configuration with gap lengths
1/10, 1/12, 1/15, 1/20, 13/60, 29/60, and its reflection. In the
first configuration the chord orders are 4, 5, and 3. If the first
left endpoint is at angle x, the square requires x = 1/8 modulo
1/4. The pentagon starts 1/10 turns later and requires x = 0
modulo 1/5. These congruences conflict since their residues differ
by 1/8, which is not an integer multiple of 1/20. Reflection
preserves the midpoint-alignment condition. Neither configuration
can occur.

This excludes every triple proper crossing and proves the distinct
crossing count formula together with the pairwise argument above.
To reproduce the classification check, convert the linked PDF with
`pdftotext -layout ngon.pdf ngon.txt` and run
`python3 check_concurrency.py ngon.txt`. The check relies on the
published classification. The Lean libraries do not supply that
classification in the screened sources, so this is a mathematical
proof with an exact rational check rather than a platform submission.
