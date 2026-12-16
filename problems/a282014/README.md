# A282014

[Sun's conjecture](https://oeis.org/A282014) counts ordered nonnegative
quadruples with x and 121x + 48(y−z) both squares. The
[reduction](../../reductions/oeis-a282014.R2.lean) proves a(16n) = a(n)
by the same parity descent as [A282013](../a282013/README.md).
@wzwzwz9394 also gave this observation on the desk on December 12.

Write x = r², u² = 121x + 48(y−z), s = y+z and D = u²−121r².
The remaining problem above 671 for inputs indivisible by 16 is to
find two distinct nonnegative tuples (r,u,s,w) satisfying

    D² + 2304(2r⁴ + s² + 2w²) = 4608n,    |D| ≤ 48s.

The equation implies 48² divides D², so d = D/48 is integral.
After division by 2304 the equation gives d ≡ s modulo 2.
The bound therefore makes y = (s+d)/2 and z = (s−d)/2 nonnegative
integers. Recovering the two nonnegative square roots from the original
tuple proves that distinct parameter tuples give distinct representations.

For the [finite proof](../../proofs/oeis-a282014.R2.H1.lean) the generator
enumerated x among 0,1,4,9,16,25 and the other coordinates from 0 to 32.
Counts from 0 through 671 agreed with the [OEIS table](https://oeis.org/A282014/b282014.txt).
Lean verifies the witnesses directly, requiring distinct pairs on all
630 eligible inputs except the nine listed values, where one suffices.
