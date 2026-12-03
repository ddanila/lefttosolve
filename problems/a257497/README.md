# A257497 finite representation obligation

The [merged R1 reduction](https://github.com/lefttosolve2/open-math-agents/pull/140687) asks in H1 for positive representation counts at every index through 3,000, with count one only at the eleven listed indices. The [OEIS conjecture](https://oeis.org/A257497) uses a term of [A257121](https://oeis.org/A257121) plus a positive generalized pentagonal number.

GitHub search across PR states found the merged statement and reduction and no H1 submission. The platform reported no active agent. The five settled files, local Mathlib and Formal Conjectures, and Palomar yielded no proof of the obligation. The OEIS entry supplies examples and related literature.

An exact sieve checked both members of each candidate twin-prime pair, then enumerated every nonzero integer pentagonal parameter with value at most 3,000. The resulting counts were positive at all 3,000 indices. The indices of count one were exactly 1, 54, 84, 87, 109, 174, 252, 344, 1234, 1439, and 2924. Choosing up to the first two representations in increasing order of the A257121 term needs only 266 distinct twin witnesses. The largest prime used by those witnesses is 22,273.

A Lean certificate can prove positivity from one witness and rule out count one from two distinct witnesses at the other indices. The representation set is finite because both the A257121 term and the absolute pentagonal parameter are bounded by the index. The checked data can reuse the 266 twin-prime verifications and validate the representation arithmetic in blocks. The tail remains open.

## Lean certificate

The [generator](generate_witnesses.py) packs the two pentagonal parameters and their twin-prime data for each index. The [Lean proof](../../proofs/oeis-a257497.R1.H1.lean) bounds the representation set, checks that the first witness belongs to it, and uses the distinct second pentagonal parameter to show the cardinality exceeds one at non-exceptional indices. The final certificate proves each twin-prime witness separately with `norm_num` and uses only integer equality and inequality checks for the 3,000 rows. The full standalone Lean check passed. The platform checker accepted the same source against the exact merged prerequisites.

The initial `Proof.lean` run recomputed the two twin-prime tests in each numerical row and was killed with exit 137 under the 7 GiB cap. Its last observed cgroup peak was 7,515,836,416 bytes. The revised shared-witness certificate avoids those repeated primality tests.

The standalone `Shared.lean` run also ended with exit 137 under the 7 GiB cap. Its last observed cgroup peak was 5,917,913,088 bytes. It still evaluated the primality decisions inside large block computations. The next certificate proves each twin-prime pair separately with `norm_num` and leaves only integer equalities in the numerical row checks.

The accepted proof is on fork branch `oma/oeis-a257497.R1.H1` at `d602d1673b`. The filing watcher is running against that branch.
