# A400487

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/46582) asks whether almost every positive integer has the same finite total stopping time as one of its neighbors. The count is over dyadic endpoints, but density one there is equivalent to ordinary natural density one. Between successive dyadic endpoints the complement count is bounded by the count at the larger endpoint, and the denominator changes by a factor at most two. [OEIS A400487](https://oeis.org/A400487)

The conjecture would follow from the conjunction of density-one arrival at 1 and the [A400983 coincidence conjecture](../a400983/README.md). Every Collatz step on a positive integer decreases the value by at most a factor of two. Hence neither orbit from m or m+1 can hit 1 before floor(log₂ m) steps. If the two trajectories meet within that cutoff and one reaches 1, their first arrival times are equal, including the case where they meet at 1 itself. Thus the intersection of those two density-one sets would be enough.

More concretely, the exact 16-step residue test from A400983 and its translate cover 39,088 of 65,536 residues when either neighbor is allowed. At sufficiently large inputs in those classes there is a simultaneous coincidence before the first possible arrival at 1. This is coverage by coincidence certificates, and an arrival at 1 is still required for the stopping-time statement.

Memoized exact trajectories to 1 gave counts 620, 44,511, and 182,048 on the first 2^10−1, 2^16−1, and 2^18−1 positive integers respectively, including the right neighbor of the last tested input. The uniform density-one claim remains open.
