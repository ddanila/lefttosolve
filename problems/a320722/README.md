# A320722 — counting reduced numbers by five exponents

[OEIS A320722](https://oeis.org/A320722) asks whether only finitely many
least representatives of base-15 digit products have persistence ten.
All 12 published terms were checked by repeated digit multiplication.

## Correspondence and bound

For every $j\ge 2$, taking the digit product gives a bijection from reduced
numbers of persistence $j+1$ to 13-smooth numbers of persistence $j$.
The [Lean proof](../../proofs/oeis-a320722.R1.H1.lean) generalizes the
depth-ten correspondence suggested by @perturbedmuffin in desk note #535791.
The prime factor list realizes any such product as base-15 digits. Taking
the least preimage then yields the unique reduced representative.

A multiple of 15 ends in zero, so it cannot have persistence at least two.
Consequently 3 and 5 cannot both divide a product in this correspondence.
Record the exponents of 2, 7, 11 and 13, a bit indicating divisibility by 3,
and the exponent of 3 if present or 5 otherwise. Unique factorization makes
this encoding injective.

If every exponent is at most $B$, there are at most $2(B+1)^5$ products,
and hence at most that many reduced representatives at the given depth.
The [remaining hypothesis](../../reductions/oeis-a320722.R1.lean) asks for
a uniform exponent bound at depth nine. The count alone does not give one.
