# A300396

[Sun’s conjecture](https://oeis.org/A300396) asks for a positive representation count for every n greater than one and says a count of one implies membership in a specified list. A representation has four nonnegative coordinates whose squares sum to n², with z ≤ w, x + 63y an odd power of two, and either 2x or y a power of four. Unlike [A300356](../a300356/README.md), this permits y > x.

## The converse

The [reduction](../../reductions/oeis-a300396.R1.lean) and [finite proof](../../proofs/oeis-a300396.R1.H1.lean) give exactly one representation at every listed input. Scaling by four preserves both power conditions. For even m, two applications of the square residues modulo eight force every coordinate of a representation at 4m to be divisible by four. Thus a(4m) = a(m). See also @wzwzwz9394’s scaling argument in desk note #2436156.

For n ≤ 1774 the first two coordinates come from just 16 possible pairs. Indeed x + 63y ≤ 64n < 2^17 and max(2x,y) < 4^6. The proof checks both choices of the power of four and recovers w by square root after enumerating z. The 22 exact counts cover the twelve isolated odd inputs, 2 and 4, and twice each of 3, 5, 7, 11, 15, 19, 23 and 887. For example, the only tuple at 1774 is (8, 520, 14, 1696).

At four times each isolated odd input, two distinct explicit witnesses rule out a count of one. Scaling is injective even when m is odd. It remains to construct two representations at every unlisted n greater than one with 4 not dividing n.
