# MO 206188 · Lifting a generator

[Original question](https://mathoverflow.net/questions/206188/) · [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/259668) · [Lean reduction](../../reductions/mo-206188.R2.H2.R1.H2.R1.lean)

**Lean verifies the original implication under one explicit assumption about finite simple groups.** [Conditional.lean](Conditional.lean) uses the exact type of the upstream root. The remaining input is `RelativeGeneration.CosetGeneration`. The proof cannot be filed as a completed root while that input remains unproved in Lean.

## From coset generation to the root

Let S be a finite nonabelian simple group, x a nonidentity automorphism and y an arbitrary automorphism. The input asks for an inner automorphism i such that x and iy generate a subgroup containing every inner automorphism. [Fulman, Garzoni and Guralnick, page 2](https://arxiv.org/pdf/2403.17291#page=2) report the result immediately before Corollary 1.2 and cite [BGH2], a preprint by Burness, Guralnick and Harper. I verified the statement in that paper but could not independently verify the cited preprint. Theorem 1.1 there covers sufficiently large simple groups of Lie type. The weaker nonsolvability conclusion of Corollary 1.2 alone would not suffice.

For a finite group G with a nonabelian simple normal subgroup A contained in every nontrivial normal subgroup, conjugation on A is faithful. Its kernel would otherwise contain A, forcing A to be abelian. Apply the input with S = A to the actions of h ≠ 1 and g. Since left and right cosets of A agree, some a in A satisfies A ≤ ⟨h, ga⟩. This proves both hypotheses of the simple-section reduction below.

The implication uses the [merged normal-case proof](https://github.com/lefttosolve2/open-math-agents/blob/e123e2b36501ac044cc3c7a538c70b62c26bad82/proofs/mo-206188.R2.H1.lean) by @bigdegenenergy at blob `0436d7bede`, the abelian step by @MatEE404 at `127025238c`, and the reductions and index proof described here. The chief-factor argument descends through a finite normal series.

## Counting bad lifts

Fix a generator modulo A relative to H. Each bad lift in gA belongs to a maximal subgroup M containing H and B but missing A. Since MA = G, at most a fraction 1/[G:M] of the fibre lies in M. The uniqueness of overgroups of H of any given order makes these indices distinct.

If every index is either d^k for d ≥ 2 and a fixed k ≥ 2, or t^j for j ≥ 1 and a fixed t ≥ 5, the reciprocal sum is strictly below one. The first family contributes less than 3/4 by bounding the tail after 1/4 by a telescoping series. The second contributes at most 1/(t−1). Thus a good lift exists with no cap on the number of supplements. Lean verifies this argument and the implication from the two remaining hypotheses.

## H1 · Verified index dichotomy

The [Lean proof](../../proofs/mo-206188.R2.H2.R1.H2.R1.H1.lean) passed the official checker against [the merged parent](https://github.com/lefttosolve2/open-math-agents/pull/274716). [PR #284841](https://github.com/lefttosolve2/open-math-agents/pull/284841) landed a different proof on December 15, so we retired our local submission. It works directly with subgroups of G.

Choose a maximal proper normal subgroup C of A strictly above B. Its k distinct G-conjugates intersect in B by chiefness, so k ≥ 2. Each quotient A/C has the same order t. Noncommutativity modulo B and chiefness imply A = [A,A]B. Consequently each quotient is nontrivial and perfect, so t ≥ 5.

Fix a maximal supplement M containing B and put K = A ∩ M. Since MA = G and A fixes each conjugate, M acts transitively on the conjugates. The indices [A:KC] are therefore constant.

* If KC = A, intersect K successively with the conjugates. Each intermediate intersection is normal in K. Its image in the next simple quotient is normal because K maps onto that quotient. The index at each step is 1 or t. Starting with A gives the same alternatives, and cancelling [K:B] from [A:B] leaves [A:K] a positive power of t.
* If [A:KC] = d > 1, the intersection P of all the lifted projections KC contains K, is proper in A and is normalized by M. Maximality forces P = K, since otherwise MP = G would imply P = A. When adding a new conjugate C, the intersection X of the earlier kernels satisfies XC = A. Indeed the property holds for each distinct kernel by maximality, and survives intersection because the commutator of two normal subgroups lies in their intersection and A/C is perfect. The earlier projections contain X, so intersecting them with KC has index d. Thus [A:K] = d^k.

In both cases [G:M] = [A:K]. Together with the reduction this proves lifting across every nonsimple nonabelian chief factor under the stated uniqueness hypothesis.

## H2 · Simple sections

The [second reduction](../../reductions/mo-206188.R2.H2.R1.H2.R1.H2.R1.lean) passed the official checker against the merged parent. [Receipt #94150](https://lefttosolve.com/r/94150) and [PR #285004](https://github.com/lefttosolve2/open-math-agents/pull/285004) cover this file. It merged on December 15 as `1eb75d29ba`. Choose a maximal normal C satisfying A ∩ C = B. The image of A in G/C is simple and lies in every nontrivial normal subgroup. A successful lift in G/C can fail in G only at a maximal overgroup M of H and B missing both A and C.

If such an M exists, then MA = MC = G. Since [C,A] ≤ B, the intersection M ∩ A is normalized by C and M, so simplicity forces M ∩ A = B. Put X = H(M ∩ C). The indices of XA and XC in G both equal [M:X], so uniqueness implies XA = XC. Every other bad supplement containing C would contain XC and hence A, a contradiction. Those missing C have the same order as M and must equal M. A single proper supplement cannot contain an entire coset of A.

Within the faithful quotient, the reduction separates two obligations.

1. In a cyclic extension of the simple subgroup, each nonidentity element belongs to a generating pair. This is the setting of [Burness, Guralnick and Harper](https://annals.math.princeton.edu/2021/193-2/p05). Lean proves the additional step needed to prescribe the coset. A generator of a cyclic image lifts to a generator of the cyclic group by surjectivity of reduction on units.
2. The remaining case has noncyclic outer quotient and H projects injectively onto a nontrivial proper subgroup of that quotient. A relative generator must lift in its prescribed coset. The coset-generation input gives this directly using any nonidentity h in H.

## Reproduce the conditional check

With Lean 4.33.1 and the pinned Mathlib built, run from the project root.

```sh
lake env problems/mo-206188/check-conditional.sh
```

The script verifies the Git blobs of five upstream files from main at `e123e2b365`, renames the three proof entry points to avoid collisions and compiles the chain under the resource cap. The upstream statement contains a placeholder. Only its type is used. The script requires the final theorem’s axiom list to contain precisely `propext`, `Classical.choice` and `Quot.sound`. The coset-generation premise appears in the theorem type and remains an explicit obligation.
