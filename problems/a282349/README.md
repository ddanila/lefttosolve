# A282349

[Pollock’s conjecture](https://oeis.org/A282349) asks whether every nonnegative integer is a sum of seven octahedral numbers, allowing zeros. The upstream tree already covers 0 through 2000.

## An explicit family

Write O(t) = (2t³+t)/3. For any center a and displacement x ≤ a,

    O(a+x) + O(a−x) = 2O(a) + 4ax².

Following the pairing idea in [Brady](https://arxiv.org/abs/1509.04316), take three pairs at one center. The [Lean proof](../../proofs/oeis-a282349.R1.H2.R1.H2.R1.H1.lean) represents every

    6O(a) + O(t) + 4ar

with 0 ≤ r ≤ a², r indivisible by four and r ≢ 7 modulo eight. Legendre gives three displacements whose squares sum to r. The formal three-square theorem comes from [@xor2k’s A267534 proof](https://github.com/lefttosolve2/open-math-agents/blob/90c2dc661bd4598748173b413a52f71c44a7cfcf/proofs/oeis-a267534.lean).

## Counting distinct values

The [reduction](../../reductions/oeis-a282349.R1.H2.R1.H2.R1.lean) chooses the largest power of two q with 896q³ ≤ N, for N ≥ 896. Set a = 4q. Choose 0 ≤ t < 8q and r = 8j + b with 0 ≤ j < 2q² and b in {1,2,3,5,6}. Every value is at most 896q³. Equality of two outputs forces 16q to divide the difference of the octahedral numbers. After multiplying by three, this difference factors as the difference of the indices times an odd integer. Thus the indices coincide, and so do the parameters r.

This gives 80q³ distinct values, more than N/90 since N < 896(2q)³. The remaining claim H2 asks for representations above 2000 outside the family for every possible center. The count alone does not settle it.
