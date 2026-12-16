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

## Testing a half-unit shift

The [direct enumeration](centers.cpp) allows three pairs with index sums a, a, c and a free seventh term. Equal centers (c = a) leave exactly 1,368 gaps in [2,001, 20,000,000], the last at 2,354,818. Allowing c = a−1 or a+1 fills every gap in that interval. This is a finite C++ check, separate from the Lean density theorem. It leaves the unrestricted tail open.

For a pair of index sum a and absolute difference x, the pair contributes (a³+2a+3ax²)/6. Thus a possible next proof target is to find nonnegative integers a,c,t,x,y,z satisfying

    6n = 2a(a²+2) + c(c²+2) + 3a(x²+y²) + 3cz² + 6O(t),

with |a−c| ≤ 1, x,y ≤ a of the same parity as a, and z ≤ c of the same parity as c. The index pairs are (a±x)/2, (a±y)/2 and (c±z)/2. An argument for the shifts must account for the two-square condition on the residual after choosing z and t. Legendre's three-square theorem alone does not ensure this.

The replay uses the original polynomial directly. For fixed a the pair sum is minimized at the most balanced pair by convexity. The program enumerates the distinct six-term sums for equal centers, adds the seventh term, then checks only the gaps for a shifted pair. All indices considered are below 625, so the intermediate integer products fit signed 32-bit arithmetic.

From the repository root, run

```sh
scripts/capped.sh g++ -std=c++17 -O3 -Wall -Wextra -Werror problems/a282349/centers.cpp -o .oma/a282349-centers
scripts/capped.sh .oma/a282349-centers
```
