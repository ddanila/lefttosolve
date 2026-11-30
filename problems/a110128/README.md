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

## Fixed-dimensional coefficient sum

The partition sum can also be expressed using five integer summation
indices. Let `a = ceil(n/2)`, `b = floor(n/2)` and define

```text
W(t) = t(1-t)/(1+t).
```

The coefficient of `t^s` in `W` records the sign and orientation
choices of one matched pair of runs of size `s`. For a table with
cells `i,j,k,l` in row-major order, the rows give the source parity
paths and the columns give the target parity paths. Its contribution
is

```text
(i+j)! (k+l)! (i+k)! (j+l)! / (i! j! k! l!)
  * sum_d [t^d] W(t)^i * [t^(a-d)] W(t)^j
          * [t^(a-d)] W(t)^k * [t^(b-a+d)] W(t)^l.
```

Sum over nonnegative cells with row and column margins bounded by
`(a,b)`, and over `0 <= d <= a`. A coefficient with negative
index is zero. To count the arrangements, temporarily distinguish
the matched run pairs within each cell. Order them on each of the
four paths independently, then divide by the factorials for
relabeling within cells. The exponent constraints enforce the
length of each path. This counts the same signed triples of
source subsets, target subsets, and isomorphisms as the partition
sum. It agrees with exhaustive counts through size 8.

For positive `k`, the coefficient of `t^m` in `W(t)^k` is
zero for `m < k). For `m >= k` it is

```text
(-1)^(m-k) * sum_{u=0}^{min(k,m-k)} binom(k,u) binom(m-u-1,k-1).
```

This follows by expanding `(1-t)^k (1+t)^(-k)`. The expression
gives a fixed-dimensional factorial and binomial sum for each
parity of `n`, which is a target for creative telescoping.
An annihilating certificate for the stated operator is still needed.

## Operator degree

The paper's postscript reports degree 40. Its accompanying
`ResPermsRM.txt` help for `Ope22KKv` reports degree 64, which
agrees with the merged statement. The statement's 25 coefficient
polynomials have no common nonconstant factor over the rationals.
Reducing them modulo 1,000,000,007 preserves every leading
coefficient and gives a polynomial gcd of degree zero. This
rules out lowering the degree by canceling a common scalar
polynomial. [Maple package](https://sites.math.rutgers.edu/~zeilberg/tokhniot/ResPermsRM.txt)

Parsing the Maple operator by shift and power of `n` gives an
exact match for all 25 coefficient lists in the merged statement.
The degree discrepancy in the postscript therefore does not
identify a second operator in the accompanying package.
