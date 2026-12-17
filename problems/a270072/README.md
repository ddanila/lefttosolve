# A270072 and new prime divisors

The [statement](https://lefttosolve.com/p/oeis-a270072) starts with
four live rows. Encoding the rows as bits of x, the three aligned profiles
are x, 2x and 4x. XOR selects positions with one or three live neighbors
in the triple. Clearing their intersection gives precisely the next profile.
This uses the evolution in the Lean statement, including 143881404513 at
generation 17.

[The search](search.cpp) found a new prime divisor at every generation
from 0 through 4095. For a term a, let P be the product of earlier terms.
Repeatedly divide a by its gcd with P until the gcd is one. This removes
every power of every old prime. The remainder exceeds one exactly when a
new prime exists.

A binary tree stores products of consecutive terms. Pass P modulo the
subtree product down the tree. The left child's prefix is unchanged, and
the right child's prefix includes the left product. Each child product
divides the parent product, so modular reduction preserves the invariant.
The leaf residue suffices for every gcd because each remaining quotient
divides the original term.

Run with GMP development headers installed.

```sh
g++ -O3 -Wall -Wextra problems/a270072/search.cpp -o .oma/a270072 -lgmpxx -lgmp
scripts/capped.sh .oma/a270072
```

As a negative control, replacing leaf 17 with 45 before forming internal
products makes the check stop there. Generation zero already contains 3 and
5. The finite check gives no uniform lower bound on the stripped remainder.
