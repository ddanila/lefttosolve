# A353077 perfect difference sets

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/131022)
asserts existence of a cyclic difference set of size `k` in order
`k(k-1)+1` exactly when `q = k-1` is a prime power.

For prime-power `q`, Singer's construction gives the forward existence
result. Identify the cyclic group with
`F_(q³)^× / F_q^×`, and take the projective points in the kernel of the
field trace. The kernel is two-dimensional over `F_q`, so it gives
`q+1` points. A nonidentity coset represented by `a` gives a distinct
translate of this line. Otherwise the trace linear forms with
coefficients `1` and `a` would have the same kernel, so would be
nonzero scalar multiples over `F_q`. Nondegeneracy of the trace pairing
would imply `a ∈ F_q^×`. Distinct lines intersect in one projective
point, giving exactly one ordered difference for the coset.

Conversely, from any difference set in the statement, take residues as
points and translates of the set as lines. Every two distinct points
determine exactly one translate by uniqueness of the ordered difference.
Two different translates likewise meet once. The result is a projective
plane of order `q` with a regular cyclic group on points. Excluding
non-prime-power `q` is the cyclic projective-plane prime-power conjecture.
Baumert and Gordon verified the exclusion through order two billion.
[Computational result](https://arxiv.org/abs/math/0304502)

An exact backtracking check for row sizes 3 through 9 found a solution
at every size except 7. A solution must realize the ordered difference 1,
so translating that pair to 0 and 1 is sufficient. The search appends
residues in increasing order and rejects each extension that repeats an
ordered difference. Each returned row was independently checked by sorting
its ordered differences. At size 4 it returned `[0, 1, 3, 9]`, as in
[OEIS](https://oeis.org/A353077).
