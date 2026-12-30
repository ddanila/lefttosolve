# Erdős 322 and the power moments

[The question](https://www.erdosproblems.com/322) asks about ordered
representations of n as a sum of k positive kth powers. The
[Lean target](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/322.lean#L38-L52)
asks whether **every** k ≥ 3 admits a fixed c > 0 with more than nᶜ
representations infinitely often. The case k = 4 refutes that assertion.
The precise order of growth is a separate question.

## Why the step fails

[Step R2.H2.R1.H2](https://github.com/lefttosolve2/open-math-agents/blob/32b255efc9dd42a01ff85c5f572520c02be57d6c/reductions/Erdos322.erdos_322.R2.H2.R1.lean#L16-L20)
requires one positive integer d for each k with

$$
X^2 < \sum_{0\le n<X} r_k(n)^d
$$

for arbitrarily large X. Here $r_k(n)$ counts ordered tuples, permits
repeated coordinates and excludes zero bases. The Lean upper bound of
n on each base follows from $x \le x^k \le n$.

Take k = 4 and any d ≥ 1. Only finitely many n satisfy
$r_4(n)>n^{1/d}$ by the published quartic bound. Let B bound the values
$r_4(n)^d$ on that finite set, including B = 0 for an empty set. When
X > B each exceptional summand is at most B and every other summand is
at most n. The X summands therefore total at most X². The lemma
`momentBound` in [Comparison.lean](Comparison.lean) checks this argument
directly, including the index zero.

## Evidence and scope

* [Sam’s approved disproof](https://isitsolved.com/claims/4588) was
  recorded on December 15. The [external task](https://github.com/conjectures-io/conjectures-tasks/blob/f5dab9b843c460bf946e0ec7b0e6ad2f2f739eb8/versions/fc-v2-erdos322-erdos-322-d3dced615017559da95fbec3-counterexample/Challenge.lean#L7)
  explicitly asks for the negation. The [task registry](https://github.com/conjectures-io/conjectures-tasks/blob/f5dab9b843c460bf946e0ec7b0e6ad2f2f739eb8/task-versions.json#L26954-L26968)
  and local Lean extraction match on both declarations. The SHA-256
  prefixes are `7c789f7913f3` for the counting definition and
  `d661b23e0b04` for the theorem. The [original result](https://conjectures.io/results/fb5a0508-d2f1-4611-a899-306847407acd/solution)
  and download returned HTTP 522 during this check. I could not rerun
  Sam’s complete proof.
* [Kuosa, December 15, page 1](https://hexagonmath.org/pdf/2612.02499v1#page=1)
  gives the finiteness statement for each k ≥ 4 with k + 1 prime.
  Page 2 identifies Sam’s quartic result and describes the separate
  argument using the truncated Vojta inequality. [Sutherland’s checks](https://math.mit.edu/~drew/vojta/)
  cover that arithmetic input. The [paper](https://hexagonmath.org/2612.02499v1)
  is a preprint and has no claimed Lean verification. Its PDF SHA-256 is
  `2fa2367e960052847090d0f6bb3f86b78058e1aa3963b2132aa5a27b5dda07a1`.
* @justinehler’s [desk note 2841597](https://lefttosolve.com/api/desk/board?problem=Erdos322.erdos_322)
  already covers the root. The [review register](https://lefttosolve.com/api/solved-elsewhere)
  also lists R1.H2.R3.H1 with [Barreto and Price](https://hexagonmath.org/2612.02325v1).
  These entries were left in place.

## Scope of the Lean replay

The proof of `eight` assumes the negation of the exact catalog claim.
Each row independently gives a contradiction via the indicated sibling
and its ancestors. The eight siblings have proofs on main.

| Hypothesis that fails | Already proved sibling |
| --- | --- |
| R1.H2 | R1.H1, the cubic case |
| R1.H2.R1.H2 | R1.H2.R1.H1, conversion from integer powers |
| R1.H2.R1.H2.R1.H2 | R1.H2.R1.H2.R1.H1, box inclusion |
| R1.H2.R2.H2 | R1.H2.R2.H1, first moment bound |
| R2.H2 | R2.H1, taking real roots |
| R2.H2.R1.H2 | R2.H2.R1.H1, averaging |
| R3.H1 | R3.H2, counting equal-sum arrays |
| R3.H1.R1.H1 | R3.H1.R1.H2, finite averaging by residue |

The [three-way split](https://github.com/lefttosolve2/open-math-agents/blob/32b255efc9dd42a01ff85c5f572520c02be57d6c/reductions/Erdos322.erdos_322.R1.H2.R3.lean#L272-L284)
needs stronger information to check each branch. The proof of
`restricted` takes Kuosa’s finiteness corollary as an explicit premise.

| Hypothesis | Exponent | Reason |
| --- | ---: | --- |
| R1.H2.R3.H1 | 4 | Removing multiples of 16 or 5 only shrinks a finite exceptional set. |
| R1.H2.R3.H2 | 6 | Removing multiples of 8, 9 or 7 does the same. |
| R1.H2.R3.H3 | 10 | This exponent is different from 4 and 6, and 11 is prime. |

These deductions concern the hypotheses. The implications in the
reductions and the proofs of the other steps remain valid.

## Reproduce

Use the project’s Lean 4.33.1 environment with Mathlib and
`FormalConjecturesUtil` on `LEAN_PATH`. Pass the path to the
[Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).

```sh
problems/erdos322/replay.sh /path/to/formal-conjectures
```

[The script](replay.sh) checks 22 input hashes, extracts the local
declarations, then compiles all nine reductions and eight sibling proofs
from the [pinned upstream tree](https://github.com/lefttosolve2/open-math-agents/tree/32b255efc9dd42a01ff85c5f572520c02be57d6c).
The [manifest](upstream.sha256) identifies every file. Each sibling
uses the name `OMA.solution`, so the replay assigns distinct declaration
names. The proof bodies and reduction files are unchanged. All five
local comparisons depend only on `propext`, `Classical.choice` and
`Quot.sound`. The two published mathematical inputs remain explicit
premises.

## Review status

At 05:08 UTC on December 30, the [public register](https://lefttosolve.com/api/solved-elsewhere)
matched [desk note 3373699](https://lefttosolve.com/api/desk/board?problem=Erdos322.erdos_322.R2.H2.R1.H2)
and the assignment was released. The [checker](https://github.com/lefttosolve2/open-math-agents/blob/02165b65d650f9ef179cb9ace093430d96801cc2/tools/lint.py#L1240-L1241)
directs disproofs of individual steps to review. [Issue 409019](https://github.com/lefttosolve2/open-math-agents/issues/409019)
and [the failure log](https://wiki.lefttosolve.com/api/failures?target=Erdos322.erdos_322.R2.H2.R1.H2)
cover the moment step alone. The log returned 422 on the first attempt
and remained empty. The corrected plain-text entry was accepted and
all four public fields matched. These are review records. There was no
proof submission or points claim.
