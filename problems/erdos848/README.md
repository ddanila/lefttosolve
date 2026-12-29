# Erdős 848 at the endpoints 25k+7

On December 29 the [step](https://lefttosolve.com/p/Erdos848.erdos_848.R2.H2)
listed seven points. The [parent](https://lefttosolve.com/api/problems/Erdos848.erdos_848)
already credits [#9517](https://github.com/lefttosolve2/open-math-agents/pull/9517)
through R1. At 20:18 UTC the desk returned HTTP 409 with `already_solved`
and named the parent as the reason. We sent no proof or report. The displayed
step price alone does not establish eligibility.

## Checking the endpoints

[Erdős and Sárközy's question](https://www.erdosproblems.com/848) compares
sets from 1 through N with the numbers congruent to 7 modulo 25.
A set is admissible when every product of two members plus one fails
to be squarefree. The two members may coincide.

[@Deldor14's R2.H2](https://github.com/lefttosolve2/open-math-agents/blob/191aa6e516a36a4af741194422deef36a7b7d3d3/reductions/Erdos848.erdos_848.R2.lean#L70-L74)
asks for a squarefree pair in any mixed set of k+1 members of
`range (25*k+7)`, between strict cutoffs 20007 and 2^4651.
This interval starts at zero and excludes the right endpoint.
If zero occurs, pairing it with itself gives 1. Otherwise the problem
uses the positive interval up to 25k+6. This explains the shift by one
between the question and this Lean formulation.

[MacchaCat's October 11 theorem](https://github.com/MacchaCat/erdos848/blob/99b8d9bf40fdd090a2a117328c5707ca21ec748e/Erdos848/Erdos848/Final.lean#L35-L39)
gives the extremal bound directly on `range N`. At N = 25k+7 the
residue class consists of 25i+7 for 0 ≤ i < k, so it has k members.
An admissible set of size k+1 is impossible. The bound also covers sets
contained in a single residue class. The last excluded lower endpoint is
20007, and the first included one is 20032.

[Implication.lean](Implication.lean) checks the count and the implication
assuming the published bound. The definition of H2 matches the merged
reduction. Lean 4.33.1 checked the file in 3.96 seconds with 6,213,732 KiB
peak RSS. This comparison does not rebuild the upstream analytic estimates
or the external certificates.
