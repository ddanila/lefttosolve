# A337366 · Three cubes for products of composite numbers

[Altug Alkan's conjecture I](https://oeis.org/A337366) asks whether the
product of the first n composite numbers is a sum of three nonnegative
cubes for every n except 1. The empty product is 1.

## Exact criterion

The [reduction](../../reductions/oeis-a337366.R1.lean) proves an equivalence
for every positive integer N. Try the smallest root z with 3z³ ≤ N and
each positive divisor d of N − z³. Put q = (N − z³)/d and take the integer
square root w of ⌊(4q − d²)/3⌋, with negative differences truncated to zero.
Accept precisely when

    w + 2z ≤ d    and    d² + 3w² = 4q.

For x ≥ y ≥ z the divisor is x + y and w is x − y. Conversely, the equality
forces d and w to have the same parity. The two missing roots are
(d + w)/2 and (d − w)/2. The inequality makes both at least z.
If a product is an earlier eligible product times t³, multiply each earlier
root by t. Strong induction removes all such cases from H2.

## Explicit certificates

The [Lean file](../../proofs/oeis-a337366.R1.H1.lean) checks every required
index through 48 and individual examples at 50, 51, 52, 54 and 100. The
last example comes from the OEIS entry. Lean identifies each new composite
by counting the composites below it, multiplies it into the prefix and
checks the three cubes directly against that product.

For the search, factor the product as B·g³ with B cube-free. For divisors
t of g, seek x³ + y³ + z³ = B·t³ with x ≤ y ≤ z. Reject remainders that
are not cubic residues modulo 7, 9, 13, 19, 31, 37 or 43. Multiply a
successful triple by g/t. At index 49 the search stopped at t = 10.
Larger divisors are untested. The search limit gives no disproof.

H2 remains open. The finite certificates and the exact criterion alone
do not establish the conjecture for all n.
