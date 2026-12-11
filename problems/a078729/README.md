# A078729 polynomial obstruction

[FactorStructure.lean](FactorStructure.lean) checks that
the integer polynomial Fₙ(X) = (X+1)⋯(X+n)+1 is irreducible
for every positive n other than 4. At n=4 the polynomial is
the square of X²+5X+5. A monic integer polynomial is primitive,
so the irreducibility conclusion also holds over the rationals.

If Fₙ=fg with two nonconstant factors, their product is 1 at
the n distinct integers −1 through −n. The values of f and g
there are equal and are all 1 or −1. Counting roots of f²−1
and g²−1 forces each degree to be n/2. Then f−g has n roots
with degree less than n, so f=g.

At the least of the evaluation points, take the member of
f−1 and f+1 whose value there is ±2. This polynomial has
n/2 distinct roots among the other evaluation points, and
the product of those linear factors divides it. If n/2 is
at least 3, at least one root is at distance at least 3,
while the other distances are at least 1. Their product
cannot divide ±2. The remaining even length 2 is excluded
because (k+1)(k+2)+1 is positive at every integer k and
a monic linear factor would give an integer root.

This is the classical product-plus-one irreducibility
argument. [Irreducibility criteria of Schur-type and Pólya-type](https://link.springer.com/article/10.1007/s00605-010-0241-9)
· [Direct argument for consecutive roots](https://math.stackexchange.com/questions/503765/prove-that-the-polynomial-x-1x-2-cdotsx-n-1-n-ge1-n-ne4-is-i)

Lean also checks that for each prime p, choosing k=p−1 makes
the value 1 modulo p. This verifies the absence of a fixed
prime divisor. Irreducibility, positive leading coefficient
and absence of a fixed prime divisor give a uniform
conditional route via Bunyakovsky's conjecture. The
unconditional prime-value step remains open.
