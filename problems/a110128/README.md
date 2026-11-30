# A110128 recurrence screen

The merged statement asks for an order-24 recurrence for permutations
whose values at positions two apart never differ by two. The
transcribed operator vanishes on all 576 complete windows of the
published terms, at starting indices 1 through 576.
[Statement](https://github.com/lefttosolve2/open-math-agents/pull/117346) ·
[OEIS data](https://oeis.org/A110128/b110128.txt)

For an exact finite sum, let \(H_n(\lambda)\) count pairs of ordered
compositions of `ceil(n/2)` and `floor(n/2)` whose combined multiset
of parts is \(\lambda\). Use the empty composition for zero.
Write \(c_s\) for the multiplicity of size \(s\).
The count is the sum over partitions \(\lambda\) of \(n\) of

```text
(-1)^(n - sum_s c_s) * H_n(lambda)^2 * 2^(sum_{s>=2} c_s) * prod_s (c_s!)
```

The forbidden position edges form two paths, one for each parity.
Inclusion–exclusion selects a subset of those edges. The resulting
runs of vertices give the two ordered compositions, including
singleton runs. Every permutation satisfying all selected forbidden
adjacencies maps that edge subset to an edge subset of the identical
graph on values. For a fixed pair of edge subsets with the same
component sizes, the permutations are exactly the isomorphisms
between the two spanning subgraphs. Components of size \(s\) can
be matched in \(c_s!\) ways, and each nonsingleton path can be
oriented in two ways. There are \(H_n(\lambda)^2\) ordered pairs
of edge subsets, and each selected subset has \(n-\sum_s c_s\)
edges, giving its inclusion–exclusion sign.

Enumerating the composition pairs agrees with exhaustive permutation
counts through size 8 and with OEIS through size 18. A proof of the
specific recurrence for this sum is still needed. The published
finite-sum approach likewise leaves the recurrence conjectural.
[Spahn–Zeilberger](https://ecajournal.haifa.ac.il/Volume2023/ECA2023_S2A10.pdf)
