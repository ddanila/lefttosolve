# A401119

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/70924) counts Frobenius orbits of permutation exponents with differential uniformity four. The [earlier reduction](https://github.com/lefttosolve2/open-math-agents/pull/140919) closed. [OEIS A401119](https://oeis.org/A401119)

For a monomial and nonzero input difference a, put x=ay. Multiplication by a^d permutes the derivative output values, so it suffices to count fibres of (y+1)^d+y^d. The operation y ↦ y+1 pairs inputs of each fibre. Doubling d squares the output and hence preserves its fibre sizes.

The inverse map, with zero mapped to zero, gives at least one orbit for every positive even field degree. Off y=0,1 its derivative is 1/(y(y+1)); any value therefore has at most two such preimages. The two exceptional inputs both give value 1, and its other preimages solve y²+y+1=0. There are exactly two such roots in an even-degree binary field because it contains the field of order four. The maximum fibre size is thus four. This is the familiar inverse-map example. [Differential properties of power functions](https://who.paris.inria.fr/Pascale.Charpin/isit-10-BCC.pdf)

An exact enumeration used binary polynomials 0x1053 and 0x4443 in degrees 12 and 14, respectively, and verified that repeated multiplication by x visits every nonzero word once before returning to 1. For one representative per exponent orbit, it counted one input per pair y,y+1. The accepted orbit counts were 3 and 13, respectively, as conjectured. The uniform exclusion of additional exponents remains open.
