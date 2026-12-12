# MO 206188 · Lifting a generator

[Original question](https://mathoverflow.net/questions/206188/) · [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/259668) · [Lean reduction](../../reductions/mo-206188.R2.H2.R1.H2.R1.lean)

## What the reduction proves

Fix a generator modulo A relative to H. Each bad lift in gA belongs to a maximal subgroup M containing H and B but missing A. Since MA = G, at most a fraction 1/[G:M] of the fibre lies in M. The uniqueness of overgroups of H of any given order makes these indices distinct.

If every index is either d^k for d ≥ 2 and a fixed k ≥ 2, or t^j for j ≥ 1 and a fixed t ≥ 5, the reciprocal sum is strictly below one. The first family contributes less than 3/4 by bounding the tail after 1/4 by a telescoping series. The second contributes at most 1/(t−1). Thus a good lift exists with no cap on the number of supplements. Lean verifies this argument and the implication from the two remaining hypotheses.

## H1 · Structural argument to formalize

Work modulo B. Write N = A/B and suppose N is nonsimple. Choose a minimal nontrivial normal subgroup T of N. Its distinct G/B-conjugates are minimal normal in N and commute pairwise since their intersections are trivial. Their product is normal in G/B, hence equals N. They cannot be abelian. Each has trivial center by minimality, so its intersection with the product of the others is trivial. Each is simple since any normal subgroup of one factor is then normal in N. Thus N is a direct product of k ≥ 2 copies of T of order t ≥ 5.

Write L = M/B and K = L ∩ N. Since NL = G/B and N fixes each factor, L permutes the factors transitively. The projections of K are conjugate. If proper, they all have the same index d ≥ 2. Their product P is proper in N, contains K and is normalized by L. If K < P, maximality gives PL = G/B, forcing N = P by intersection with N. Thus K = P and the index is d^k.

Otherwise K is subdirect. Project away the last factor. The kernel is normal in that factor by surjectivity, hence has order 1 or t. Induction on the remaining factors gives a power of t for the order of K, so its index is a positive power of t.

## H2 · Open simple case

For simple N the common exponent may be one. The same counting argument would suffice if one could bound the reciprocal sum for distinct indices of the actual maximal supplements containing H. The proof above supplies no such estimate in this case. This remains a separate mathematical obstacle to solving the root.
