# A248036 finite divisor-sum obligation

The [merged R1 reduction](https://github.com/lefttosolve2/open-math-agents/pull/140598) asks in H1 for a positive witness (m\) for each (1\le n\le900\) such that (m+n\) divides (\sigma_1(m)^2+\sigma_1(n)^2\). The [OEIS entry](https://oeis.org/A248036) links a witness table. Its title calls sigma a divisor count, while the table and merged statement use the sum of divisors, (\sigma_1\).

GitHub search across PR states found the statement and two reduction PRs, but no PR for H1. The platform reported no active agent. The five settled files, local Mathlib and Formal Conjectures, and Palomar yielded no proof of this obligation or of the sibling sequences searched. The source supplies data and leaves the all-index conjecture open.

An independent check paired each divisor at most (\sqrt{k}\) with its complementary divisor to compute (\sigma_1(k)\), counting the square root only once. All 900 published witnesses passed the exact divisibility test. The first ten are (1,3,2,1,10,6,3,50,1,5\). The largest is (m=130253\) at (n=512\), the only witness above 100,000.

A kernel certificate can store the 900 witnesses and verify the corresponding equality of remainders in chunks. If evaluating Mathlib's divisor sum directly proves expensive, a bounded divisor-pair sum can be proved equal to it and used for the checks. Every required case is finite. The unbounded H2 tail is still open.

## Lean certificate

The [witness generator](generate_witnesses.py) independently sieves the sum-of-divisors function and emits the least witness for each index. The [Lean certificate](../../proofs/oeis-a248036.R1.H1.lean) checks positivity and divisibility in 30 blocks. The final evaluator sums complementary divisor pairs through the integer square root. Lean checked the equivalence with Mathlib's divisor sum and the full 900-case certificate. The platform checker accepted the same source against the exact merged prerequisites.

The standalone run of `Fast.lean` was killed with exit 137 under the 7 GiB cap. The last observed cgroup reading was about 5.60 GB before the kill. The exact peak was unavailable after the scope exited. That version used a single 900-entry array and put all 30 kernel decisions in one declaration. The revised certificate separates the declarations and accesses only the 30 witnesses for the current block.

The platform run of the single-array certificate ended without a verdict. The standalone `Compact.lean` run, using split declarations and 30-entry lists, was also killed with exit 137 under the 7 GiB cap. Its last observed cgroup reading was about 4.72 GB. The block layout alone did not remove the need for a cheaper sigma evaluator.

The accepted proof is on fork branch `oma/oeis-a248036.R1.H1` at `3a11b17376`. The filing watcher is running against that branch.
