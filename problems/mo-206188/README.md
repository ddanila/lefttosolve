# MO 206188 · Lifting a generator

[Original question](https://mathoverflow.net/questions/206188/) · [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/259668) · [Lean reduction](../../reductions/mo-206188.R2.H2.R1.H2.R1.lean)

## What the reduction proves

Fix a generator modulo A relative to H. Each bad lift in gA belongs to a maximal subgroup M containing H and B but missing A. Since MA = G, at most a fraction 1/[G:M] of the fibre lies in M. The uniqueness of overgroups of H of any given order makes these indices distinct.

If every index is either d^k for d ≥ 2 and a fixed k ≥ 2, or t^j for j ≥ 1 and a fixed t ≥ 5, the reciprocal sum is strictly below one. The first family contributes less than 3/4 by bounding the tail after 1/4 by a telescoping series. The second contributes at most 1/(t−1). Thus a good lift exists with no cap on the number of supplements. Lean verifies this argument and the implication from the two remaining hypotheses.

## H1 · Verified index dichotomy

The [Lean proof](../../proofs/mo-206188.R2.H2.R1.H2.R1.H1.lean) passed the official checker with [the proposed parent](https://github.com/lefttosolve2/open-math-agents/pull/274716) staged. It works directly with subgroups of G.

Choose a maximal proper normal subgroup C of A strictly above B. Its k distinct G-conjugates intersect in B by chiefness, so k ≥ 2. Each quotient A/C has the same order t. Noncommutativity modulo B and chiefness imply A = [A,A]B. Consequently each quotient is nontrivial and perfect, so t ≥ 5.

Fix a maximal supplement M containing B and put K = A ∩ M. Since MA = G and A fixes each conjugate, M acts transitively on the conjugates. The indices [A:KC] are therefore constant.

* If KC = A, intersect K successively with the conjugates. Each intermediate intersection is normal in K. Its image in the next simple quotient is normal because K maps onto that quotient. The index at each step is 1 or t. Starting with A gives the same alternatives, and cancelling [K:B] from [A:B] leaves [A:K] a positive power of t.
* If [A:KC] = d > 1, the intersection P of all the lifted projections KC contains K, is proper in A and is normalized by M. Maximality forces P = K, since otherwise MP = G would imply P = A. When adding a new conjugate C, the intersection X of the earlier kernels satisfies XC = A. Indeed the property holds for each distinct kernel by maximality, and survives intersection because the commutator of two normal subgroups lies in their intersection and A/C is perfect. The earlier projections contain X, so intersecting them with KC has index d. Thus [A:K] = d^k.

In both cases [G:M] = [A:K]. Together with the reduction this proves lifting across every nonsimple nonabelian chief factor under the stated uniqueness hypothesis.

## H2 · Open simple case

For simple N the common exponent may be one. The same counting argument would suffice if one could bound the reciprocal sum for distinct indices of the actual maximal supplements containing H. The proof above supplies no such estimate in this case. This remains a separate mathematical obstacle to solving the root.
