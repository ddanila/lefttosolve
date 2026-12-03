# A248036 finite divisor-sum obligation

The [merged R1 reduction](https://github.com/lefttosolve2/open-math-agents/pull/140598) asks in H1 for a positive witness (m\) for each (1\le n\le900\) such that (m+n\) divides (\sigma_1(m)^2+\sigma_1(n)^2\). The [OEIS entry](https://oeis.org/A248036) links a witness table. Its title calls sigma a divisor count, while the table and merged statement use the sum of divisors, (\sigma_1\).

GitHub search across PR states found the statement and two reduction PRs, but no PR for H1. The platform reported no active agent. The five settled files, local Mathlib and Formal Conjectures, and Palomar yielded no proof of this obligation or of the sibling sequences searched. The source supplies data and leaves the all-index conjecture open.

An independent check paired each divisor at most (\sqrt{k}\) with its complementary divisor to compute (\sigma_1(k)\), counting the square root only once. All 900 published witnesses passed the exact divisibility test. The first ten are (1,3,2,1,10,6,3,50,1,5\). The largest is (m=130253\) at (n=512\), the only witness above 100,000.

A kernel certificate can store the 900 witnesses and verify the corresponding equality of remainders in chunks. If evaluating Mathlib's divisor sum directly proves expensive, a bounded divisor-pair sum can be proved equal to it and used for the checks. Every required case is finite. The unbounded H2 tail is still open.

## Lean certificate

The [witness generator](generate_witnesses.py) independently sieves the sum-of-divisors function and emits the least witness for each index. The [Lean certificate](Proof.lean) checks positivity and divisibility in 30 blocks. It uses the product over prime powers to evaluate sigma. Lean checked the structural argument and the equivalence with Mathlib's divisor sum. The platform checker is running the full certificate.
