# MO 143656

The exact statement identifies the vertices with distinct triples whose three coordinates are labels in separate layers. Every label occurs four times in its layer. A color class consists of triples that differ in all three coordinates. [Original question](https://mathoverflow.net/questions/143656/colouring-a-graph-whose-edge-set-is-a-special-union-of-cliques)

## Exhaustive small cases

There is no eligible configuration for k=1. For k=2, all eight binary triples occur. Their only disjoint partners are their coordinatewise complements, so four colors suffice and each label fiber forces four.

For k=3, a search enumerated the four occupied cells in each of the three 3×3 slices, sorted the slices to remove permutations in the first layer, and retained only arrays with all row and column totals four. Among 3,459 configurations there were 1,371 with chromatic number four, 2,070 with chromatic number five, and 18 with chromatic number six.

For k=4, [check-k4.cpp](check-k4.cpp) exhausts all choices of four occupied cells per 4×4 slice. Permuting second- and third-layer labels makes the first slice one of 16 representatives. The three remaining slices can be sorted because permutations of the remaining first-layer labels preserve adjacency. The search indexes the last two slices by their combined row and column counts and uses the deficits from the first two slices for a lookup. This covers all configurations, with possible repetition under other label permutations. It searches for a six-coloring by choosing an uncolored vertex with the most colors already present among its neighbors. It then verifies the returned partition against the original triples, using coordinate comparisons independent of the search's adjacency masks. All 5,866,014 cases passed.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic problems/mo-143656/check-k4.cpp -o /tmp/lts-mo143656-k4
/tmp/lts-mo143656-k4
```

These are finite computational checks. The Lean statement still needs an argument for arbitrary k. The open [reduction #113004](https://github.com/lefttosolve2/open-math-agents/pull/113004) isolates the six-clique-free coloring problem and the extension across a six-clique.

## Sharpness

The triples `001, 002, 010, 020, 100, 200` form a six-clique. For k=3, add all binary triples on labels 1 and 2 except `111` and `222`. For k=4, add all `(a,b,1+((a+b−2) mod 3))` with a and b in `{1,2,3}`, and add `333`. Each construction gives degree four at every label and contains the six-clique. Disjoint copies of the k=2 and k=3 configurations can extend the k=3 construction by any number of labels at least two. Thus for every k≥3 there is a configuration requiring at least six colors.

Upstream `66e79ddb62` held statement blob `1ff38dbe94` and no root proof. The exact proof path had no pending site receipt.

## Limits of extending a coloring across the six-clique

For the displayed clique, the label 0 in each layer occurs four times
inside the clique. An outside triple can therefore meet a clique
vertex only in that vertex's nonzero coordinate. Each clique vertex
has exactly three outside neighbors, so every list of available colors
has exactly three entries because its three outside neighbors share a label and have distinct colors. Hall's condition holds automatically for
subsets of size at most three. Larger subsets can still fail.

In the k=3 completion, every pair of outside vertices that can share a
color consists of complementary binary triples. Such a pair forbids
its common color at every clique vertex. Hence an outside coloring
extends only when all six outside triples have different colors.
Enumerating assignments up to color renaming gives eight proper
outside colorings. Exactly one extends. With colors 0 through 5
assigned in order to `112, 121, 122, 211, 212, 221`, the clique
`001, 002, 010, 020, 100, 200` can take `0, 1, 5, 3, 4, 2`.

In the k=4 completion, 27 of 115 proper outside colorings extend up
to color renaming. Using all six colors is insufficient. Assign
`0, 1, 2, 2, 0, 1, 1, 3, 4, 5` respectively to
`111, 122, 133, 212, 223, 231, 313, 321, 332, 333`.
The five clique vertices `001, 010, 020, 100, 200` have only the four
colors `2, 3, 4, 5` in the union of their lists. The count was obtained
by enumerating valid outside colorings in first-use order and testing
each against all 720 assignments of distinct colors to the clique.

These examples rule out extending every fixed outside coloring.
A proof by clique removal still needs a way to select or change the
outside coloring. GitHub lists reduction #113004 as open and reduction
#150969 as closed. The exact proof path had no pending site receipt
as of 05:27 UTC on 5 December 2026.

## Six-clique structure and two-color exchanges

A finite enumeration classifies the six-clique itself independently
of the number of labels in the full graph. Relabel a chosen vertex
to `000` and use labels 0 through 5 in each coordinate, since six
triples use at most six labels per coordinate. Of the 216 possible
triples, 90 distinct from `000` meet it. Enumerate increasing
five-element selections from those 90, extending a partial
selection only with a triple that meets every chosen triple and
keeps every label count at most four. Each of the 6,000 surviving
cliques has multiplicities `4,1,1` in each coordinate.

Call the three labels of multiplicity four the core labels. Every
pair in the clique meets at a core label because the other labels
occur once in that layer. A triple that uses only one core label
would force the other five triples to use that same label, so
each triple uses at least two. There are exactly twelve core-label
incidences, so each uses exactly two. Each layer has two triples
missing its core label. Independent relabeling therefore gives the
displayed clique. An outside triple can meet at most three of its
vertices, since the core labels are saturated and each noncore
label meets only one clique vertex. In particular there is no
seven-clique.

A two-color exchange swaps the colors on one connected component
induced by a pair of colors in the outside graph. Build the graph
of all proper outside colorings up to color renaming with these
exchanges as edges. Starting from the Hall-feasible colorings,
breadth-first search gives the following shortest repair lengths.

| Completion | 0 exchanges | 1 exchange | 2 exchanges | 3 exchanges |
| --- | ---: | ---: | ---: | ---: |
| k=3 | 1 | 3 | 3 | 1 |
| k=4 | 27 | 45 | 36 | 7 |

For the explicit k=4 obstruction above, vertex `122` is alone in
its component on colors 1 and 5. Recolor it to 5. The six clique
vertices in the displayed order can then take `5, 0, 3, 2, 1, 4`.

A separate bounded screen sampled 200 outside colorings for each of
k=5, 6, 7, and 8. It shuffled the degree stubs independently by layer,
discarded duplicate triples and failed random greedy colorings, then
tested Hall's condition before and after each exchange. The four
samples had 48, 32, 42, and 34 initial obstructions respectively.
Every sampled obstruction admitted a one-exchange repair. The
samples cover neither all completions nor all their outside colorings.
A proof still needs a repair or coloring argument for arbitrary
completions.

## Hall deficiency can stay constant during a repair

Write F(v) for the three forbidden colors at clique vertex v.
For a set J of clique vertices, its Hall deficiency is
`|J| - 6 + |⋂_{v∈J} F(v)|`. Thus four vertices are deficient
only if they have the same forbidden triple, five are deficient
when they share at least two forbidden colors, and all six are
deficient when some color is forbidden everywhere.

In the two small completions, every outside coloring reaches an
extension along exchanges that never increase the maximum Hall
deficiency. This was checked by reverse breadth-first search,
allowing an edge from a coloring of deficiency d to one with
deficiency at least d. However, 24 of the 115 colorings in the
k=4 completion have deficiency one and no exchange that decreases
it. This rules out strict decrease of maximum Hall deficiency at
each step.

For example, color `111, 122, 133, 212, 223, 231, 313, 321, 332, 333`
by `0, 1, 2, 2, 0, 3, 4, 2, 5, 1`. Recolor `313` from 4 to 3
by a singleton exchange. The maximum deficiency stays one, and
the two deficient subsets retain the same unions of available
colors. Color 4 is now unused. A singleton exchange recolors
`133` from 2 to 4, and the clique in the displayed order can take
`1, 0, 4, 3, 2, 5`. The two-step repair illustrates why a general
argument using maximum deficiency would have to account for
moves at equal deficiency.

## Complete four-label repair screen

For each layer, the outside triples have label counts `(3,3,4)`
on labels 1, 2, and 3. Slice by the first coordinate and choose
three, three, and four distinct cells of the 3-by-3 grid,
respectively. Sorting the first two slices leaves 4,116 completions.
Permuting layers and swapping labels 1 and 2 independently in each
layer leaves 211 types. The full labeled count is 8,190 because
42 completions are fixed by the first-layer swap.

Enumerate outside six-colorings up to color renaming and compute
all two-color component exchanges. Run reverse breadth-first
search from the Hall-feasible colorings, moving only to a coloring
of at least the current deficiency. All 42,793 outside colorings
across the 211 types are reached, with maximum shortest
nonincreasing repair length three. All outside colorings of
40 sampled five-label completions also pass, with the same maximum
length. The first three completed six-label samples also pass,
covering 459,502 outside colorings. For the samples, independently shuffle the outside degree
stubs in each layer with seed 143656 and skip repeated triples and
duplicate completions.

The outside graphs of the 211 four-label types have degeneracy
four, five, and six in 93, 111, and seven cases, respectively.
For instance `111, 122, 133, 212, 221, 233, 313, 323, 331, 332`
have outside degrees `6, 6, 7, 6, 6, 7, 7, 7, 7, 7`. This rules
out a uniform appeal to the theorem that all six-colorings of a
5-degenerate graph are Kempe equivalent. The theorem would also
require an extendable coloring to be established independently.
[Las Vergnas and Meyniel theorem as stated by Bonamy et al.](https://arxiv.org/abs/2112.02313)

## Extending a monochromatic independent remainder

Suppose the vertices outside the six-cliques form an independent set.
Reserve color 0 for every outside vertex. The clique-port construction
from [desk note 678768](https://lefttosolve.com/api/desk/board?problem=mo-143656)
gives a bipartite graph. Its left vertices are the six-cliques, its right
vertices are the private layer-label pairs, and its edges are the
vertices inside six-cliques. A right vertex is clean when no outside
vertex uses its layer-label pair.

This fixed outside coloring extends exactly when the subgraph on clean
right vertices has a matching covering every left vertex. In any
extension, the color-0 edges form such a matching because every
six-clique uses all six colors. Conversely, assign color 0 to a matching
that covers every left vertex. The remaining graph has degree five
on the left and at most four on the right, so König's line coloring
theorem colors its edges with the five remaining colors. In particular,
if every six-clique has at least four clean ports, then the matching
exists. Every subset of left vertices has at least four clean
incidences per vertex, and each right vertex accounts for at most four
of those incidences, giving Hall's condition.

The clean-port condition can fail even with two independent outside
vertices. Start with `000`, `111`, and `222` as core triples. For each
core triple, replace each of its three coordinates in turn by 3
and then by 4, producing three six-cliques of six triples each.
Append `333` and `444`. Every label occurs four times in each layer.
Each private label meets an outside vertex, so no clean port exists.
The two outside vertices require different colors in every
six-coloring. In the stated generation order, a checked six-coloring
is `1 0 2 4 3 5 | 2 3 1 0 5 4 | 3 2 4 5 1 0 | 0 1`.
Exact search excluded a coloring assigning 0 to both outside vertices
and independently checked the displayed coloring.

On 2026-12-05, the pinned statement blob `1ff38dbe94` still matched and
the root proof and R1 paths were absent at upstream `bee32f8a42`. The
all-state search found only merged statement #82446, open R1 #113004
and closed R2 #150969. Neither exact path had a pending site receipt.
The local checker again passed all 5,866,014 four-label cases. The
matching criterion covers a restricted outside coloring. The
six-clique-free core and arbitrary outside recoloring still need
uniform arguments. [Original question](https://mathoverflow.net/questions/143656/colouring-a-graph-whose-edge-set-is-a-special-union-of-cliques)

## Two reserved colors

Fix a proper coloring of the outside graph using colors 0 and 1. In
the bipartite graph joining six-cliques to their private layer-label
pairs, delete from the eligibility list for color (c) each edge whose
right endpoint meets an outside vertex of color (c). The coloring
extends if and only if there are two edge-disjoint matchings, one in
each eligibility list, that both cover every left vertex. Necessity
follows by restricting the two color classes. For sufficiency, color
the two matchings first. The remaining graph has degree four on the
left and degree at most four on the right, so König's line coloring
theorem gives the four remaining color classes.

Separate Hall tests can both pass while the pair of disjoint matchings
does not exist. Use ten labels, six cores ((i,i,i)) for (0 le i < 6),
and the following pairs of replacement labels, in core order. For each
core replace one coordinate at a time by either label in its pair.

| Layer | Replacement pairs |
| --- | --- |
| First | 67, 67, 89, 89, 89, 89 |
| Second | 67, 67, 89, 89, 89, 89 |
| Third | 68, 69, 78, 79, 89, 89 |

Append the outside triples `666, 777, 667, 776`. Every label occurs four
times in each layer. The outside graph is a 4-cycle with its two color
classes forced, up to swapping colors. Labels 6 and 7 are therefore
forbidden for both reserved colors in every layer. In core order, the
ports `(third,8), (third,9), (first,8), (first,9), (second,8), (second,9)`
give a covering matching for either reserved color separately. The
first clique has just one eligible edge for either color, at
`(third,8)`, so the matchings cannot be disjoint.

The counterexample rules out starting with a minimum coloring of the
outside graph in all cases. It admits a full six-coloring. With
vertices listed by core, then layer, then increasing replacement label,
and the outside triples in the order above, the verified colors are
`012345 | 450123 | 305412 | 254301 | 431502 | 543210 | 1230`.
An independent exact adjacency check verified the coloring and found
exactly the six displayed six-cliques.

For (r) reserved colors, the exact port test also requires the unused
right degree to be at most (6-r). This is automatic for (rle2).
For (r=3), every degree-four right vertex must lose an edge to a
reserved matching. Both proper three-color assignments of the displayed
outside 4-cycle, up to color renaming, extend by this criterion.

A second example in the same family forces all four outside vertices to
take different colors. Keep the outside triples and change the three
rows of port pairs to

| Layer | Replacement pairs |
| --- | --- |
| First | 67, 89, 67, 89, 89, 89 |
| Second | 67, 89, 67, 89, 89, 89 |
| Third | 68, 69, 78, 89, 79, 89 |

A repeated color would have to be on one of the two opposite pairs of
the outside 4-cycle. Either pair forbids that color at labels 6 and 7
in every layer. The first and third cliques then each need their
unique eligible edge at the same port `(third,8)`, which is impossible
in a matching. The full six-coloring
`012345 | 105423 | 534102 | 054312 | 432015 | 543201 | 1230`
was checked directly. Exact search verified both examples against the
port criterion, and verified that each graph has exactly six six-cliques.

## Independent outside sets with prescribed conflicts

Let (H) be any finite simple cubic graph. Give every edge (e=uv)
its own core label, and give every vertex of (H) a disjoint private
label. For each (e), start from ((e,e,e)) and replace one coordinate
at a time by either (u) or (v), producing six triples. For every
vertex (u), append ((u,u,u)). Each edge label occurs four times
in each layer. Each vertex label occurs once outside and once for
each of its three incident edges in each layer. The outside triples
form an independent set. A clique meeting two edge gadgets can only
meet them through a common private port, with at most three incident
edges overall. If a clique contains an outside vertex, its other
vertices either all meet that vertex in the same layer or all come
from a single incident gadget. In either case it has at most three
other vertices. Thus the six-cliques are exactly the edge gadgets.

A coloring of these outside triples extends to a six-coloring exactly
when it is a proper coloring of (H) with the six available colors.
If the ends of an edge share a color, every vertex in its six-clique
sees that color outside, so the clique cannot use it.

For the converse, split the six colors for each (uv) into complementary
three-element palettes. Give the (u)-ports a palette containing the
outside color of (v) and excluding the outside color of (u). Give
the (v)-ports the complementary palette. The two outside colors
differ, so this is possible. At a fixed (u), form a bipartite graph
with its incident edges on one side and the available colors on the
other, joining an edge to the three colors in its (u)-palette.
Its maximum degree is three. A three-edge-coloring assigns each
palette color to one of the three coordinate layers and prevents
collisions at every private port. Perform this independently for
each (u). Complementary palettes give all six colors in each
six-clique, and each outside color is avoided at its incident ports.

For (H=K_4), the four outside vertices are independent yet must all
receive distinct colors. The direct computation verified exactly six
six-cliques, all four layer counts per label, and the coloring
`012345 | 405231 | 514023 | 451320 | 352410 | 340521 | 1042`,
using the six lexicographic endpoint pairs as the core order. The
palette construction was also verified on 970 proper outside
colorings over 97 cubic graphs with 4 through 20 vertices.

## Different port pairs in the three layers

The edge gadget can also use different private pairs in its three
layers. Use one outside triple per private label and require every
private label to occur as a port three times in each layer. The
outside triples are independent, and every port meets exactly one of
them. For a fixed two-color outside assignment, the two eligibility
lists are complementary. Covering matchings in the two lists are
therefore automatically edge-disjoint. The remaining graph has maximum
degree four, so the two Hall conditions together are exactly the
extension test in this model.

A sufficient condition is an outside partition with exactly three
ports on each side at every six-clique. Partition the six colors
into two palettes of size three and assign each outside vertex a
color from the palette of the opposite side. The two port subgraphs
have maximum degree three and are three-regular on the six-clique
side. Edge-color them independently using their respective palettes.
Every six-clique uses all six colors and no port uses the color of
its outside neighbor. The argument allows a layer's pair to lie
wholly on one side, provided the three layers balance in total.

The exact partition test has one pair of inequalities for each subset
\(Q\) of six-cliques. For a private label \(u\), let \(w_Q(u)\) count
the layers in which \(u\) has an incident port in \(Q\). If
\(b_u\in\{0,1\}\) records its side, the two Hall inequalities are
\[
|Q| \;\le\; \sum_u w_Q(u)b_u \;\le\;
  \sum_u w_Q(u)-|Q|.
\]
For a fixed partition the inequalities can be checked by the two
matchings. A failed matching yields a violated inequality from its
alternating reachable set.

Exact matching enumeration found a two-color outside assignment in
all 40 sampled completions with differing layer pairings, 20 each
with six and eight independent outside vertices. None of those inputs
admitted a balanced partition under exhaustive testing. Integer programming
independently gave verified full colorings with at most four outside
colors on the same inputs. A separate check built 40 balanced
completions with six through twelve outside vertices and verified
the two-palette construction by successive matchings.

The two Hall tests cannot always be met by any outside partition.
Use nine core labels and six independent outside labels \(u_0,\ldots,u_5\).
For each core, the following ordered pairs give the indices of its
two replacement labels in the respective layers.

| Layer | Replacement pairs in core order |
| --- | --- |
| First | 01, 02, 12, 51, 45, 30, 23, 34, 45 |
| Second | 01, 02, 12, 54, 34, 42, 30, 51, 35 |
| Third | 01, 02, 12, 53, 32, 40, 35, 45, 14 |

The first three cores enforce all three pairwise inequalities among
\(u_0,u_1,u_2\). The private-label incidences connect all nine
gadgets. Each private label occurs in three core ports and one outside
vertex in every layer. A verified
six-coloring is
`251043 | 425310 | 341205 | 405123 | 135042 | 514032 | 013254 | 204315 | 521340 | 021021`,
listing each core's vertices by layer and in the written port-pair
order, followed by the outside vertices in index order. Thus the
minimum number of outside colors for this example is three.

Checking subsets of at most three cliques does not suffice for the
two-Hall test of a fixed outside partition. The following regular
completion has twelve cores and eight independent outside labels.
Each entry again gives the two private indices for its core and layer.

| Layer | Replacement pairs in core order |
| --- | --- |
| First | 25, 51, 57, 60, 36, 23, 34, 14, 71, 70, 06, 42 |
| Second | 16, 37, 23, 41, 47, 06, 53, 76, 52, 20, 04, 51 |
| Third | 23, 07, 67, 46, 65, 41, 75, 15, 13, 40, 02, 32 |

Put the outside indices (0,3,4,6) on one side and the rest on the
other. Exhaustive checks found that every subset of at most three
cores satisfies both Hall inequalities. Cores (0,7,8,11) have just
three adjacent ports on the first side, namely private index 4 in
the first layer, 6 in the second, and 3 in the third.

### Arbitrarily large minimal Hall obstructions

For every \(k\ge 3\) there is a regular completion with \(3k\) cores
and a fixed partition into two sets of \(k\) independent outside
vertices for which the smallest deficient set has size \(k\).

Use private labels \(a_0,\ldots,a_{k-1}\) and
\(b_0,\ldots,b_{k-1}\) for the two sides. Write the cores as
\(P_i,F_i,G_i\), with \(0\le i<k\) in each group. The first-layer
pairs at the \(P\) cores, in order, are
\[
(b_0,a_0),\ (a_0,a_1),\ \ldots,\ (a_{k-3},a_{k-2}),\ (a_{k-2},b_0).
\]
At \(F_i\) use \((b_i,b_{i+1})\) for \(i<k-1\) and
\((b_{k-1},a_{k-1})\) at the last core. After those assignments,
each label has occurred at most three times in the first layer.
Make a sorted list containing each label as many times as it still
needs to occur to reach three. There are \(2k\) entries. Pair each
entry in the first half with the entry at distance \(k\) in the
second half and use those pairs at the \(G\) cores. Each block of
equal entries has length at most three, so the pairs have distinct
entries.

| Layer | At \(P_i\) | At \(F_i\) | At \(G_i\) |
| --- | --- | --- | --- |
| Second | \((b_i,b_{i+1})\) | \((a_i,b_i)\) | \((a_i,a_{i+1})\) |
| Third | \((b_i,b_{i+1})\) | \((a_i,a_{i+1})\) | \((a_i,b_i)\) |

The subscripts in the table are cyclic modulo \(k\). Each label
appears exactly three times in each layer. The \(b\) side has a
covering matching that takes \(b_i\) in layer two at \(P_i\), in
layer one at \(F_i\), and in layer three at \(G_i\).

The \(a\) side matches \(F_i\) to \(a_i\) in layer two and
\(G_i\) to \(a_i\) in layer three. All \(k\) cores in the \(P\)
group together see only the \(k-1\) first-layer labels
\(a_0,\ldots,a_{k-2}\). Every proper subset of the \(P\) group
can be matched. Choose an omitted index \(j\) and use first-layer
label \(a_i\) for \(i<j\) and \(a_{i-1}\) for \(i>j\). These
matches use a different layer from the \(F\) and \(G\) matches.
Thus a set fails Hall's condition exactly when it contains all the
\(P\) cores. This rules out a bound on the size of the subsets one
needs to test for a fixed partition.

A construction check verified the layer counts and reserved edges
for \(3\le k\le100\). For \(3\le k\le6\) it also enumerated
all subsets of size at most \(k\) on both sides.

### The alternating-chain obstruction takes one swap to repair

In this model each side of a feasible partition must have the same
number of outside labels. There are \(3k\) cores, and each label gives
only three possible matching vertices, one per layer. Each side
therefore needs at least \(k\) labels. A single label change cannot
repair the alternating-chain partition above.

Swapping \(a_0\) and \(b_0\) repairs it for every \(k\ge 3\).
The table gives the two covering matchings. A pair in the table
specifies the layer and the private label of the matching edge.
The last first-layer pair of the \(G\) group contains
\(a_{k-1}\) and \(b_{k-1}\). Indeed, the first \(k\) entries of
the sorted list are the remaining \(a\) labels with one copy per
label, and the second half starts with the extra \(a_{k-1}\)
and ends with \(b_{k-1}\).

| Core | Side receiving \(b_0\) | Side receiving \(a_0\) |
| --- | --- | --- |
| \(P_0\) | \((3,b_0)\) | \((1,a_0)\) |
| \(P_i\), \(1\le i<k-1\) | \((1,a_i)\) | \((2,b_i)\) |
| \(P_{k-1}\) | \((2,b_0)\) | \((3,b_{k-1})\) |
| \(F_0\) | \((1,b_0)\) | \((3,a_0)\) |
| \(F_i\), \(1\le i<k-1\) | \((3,a_i)\) | \((1,b_i)\) |
| \(F_{k-1}\) | \((3,a_{k-1})\) | \((2,b_{k-1})\) |
| \(G_0\) | \((2,a_1)\) | \((2,a_0)\) |
| \(G_i\), \(1\le i<k-1\) | \((2,a_{i+1})\) | \((3,b_i)\) |
| \(G_{k-1}\) | \((1,a_{k-1})\) | \((1,b_{k-1})\) |

Each column uses every layer-label vertex on its side exactly once.
Thus the size of the smallest Hall obstruction can grow without
bound even when changing exactly two outside assignments suffices.

### A balanced swap can be forced to increase Hall deficiency

Use the cubic-graph construction with identical pairs in all three
layers. For an outside side \(S\), a core whose graph edge has both
ends outside \(S\) has an empty eligibility list. All other cores
can be matched to the layer-label vertices of \(S\). In the
eligibility graph on those cores, each core has at least three
neighbors and each layer-label vertex has degree at most three.
Counting incidences proves Hall's condition. The maximum Hall
deficiency of side \(S\) therefore equals the number of graph edges
with both ends outside \(S\). Summed over the two sides, the
deficiency is exactly the number of monochromatic graph edges.

Start with two copies of \(K_{3,3}\), with parts
\(012\) and \(345\) in the first copy and \(678\) and
\(9,10,11\) in the second. Delete the edges \(03\) and \(69\)
and insert \(09\) and \(63\). The resulting graph is connected,
cubic and bipartite, so a feasible balanced partition exists.

Choose the initial side \(S=\{0,1,2,9,10,11\}\). The two inserted
edges are the only monochromatic edges. A vertex incident to one of
them contributes an increase of one to the number of monochromatic
edges when recolored alone. Every other vertex contributes an
increase of three. A swap between opposite sides adds the two
contributions, subtracting two if the two vertices are adjacent
because the edge between them remains bichromatic. No two opposite
vertices incident to monochromatic edges are adjacent. Every swap
thus increases the total deficiency by at least two.

The swaps \((0,3),(1,4),(2,5)\) give successive deficiencies
\(4,4,0\), so the minimum possible peak along a repair is exactly
four. Exhaustive enumeration of the 36 initial swaps found 12
with deficiency four, 16 with deficiency six, and 8 with
deficiency eight.

### The required deficiency increase is unbounded

Let \(L\ge4\) be even. Build a cubic bipartite block from the
\(L\)-by-\(L\) square torus. Replace every cell by a 4-cycle with
vertices marked east, north, west and south in that order. Join
facing marks in neighboring cells. Within a cell, use one color
on east and west and the other on north and south. Reverse this
assignment in cells of odd coordinate sum. This is a bipartition
because every torus edge joins cells of opposite parity.

Any vertex set \(U\) of size \(2L^2\) or \(2L^2+1\) in the block
has at least \(L/4\) boundary edges. To see this, let \(t\) be the
number of cells containing both vertices in \(U\) and vertices
outside \(U\). These cells contribute at least \(2t\) boundary
edges inside their 4-cycles. If \(t\ge L/8\), this proves the bound.
Otherwise the set of full cells has size between \(L^2/4\) and
\(3L^2/4\). It has at least \(L/2\) boundary edges on the torus.
Indeed, each mixed row contributes at least two horizontal
boundary edges. If fewer than \(L/4\) rows are mixed, there must
be both a full row and an empty row, and every column contributes
at least two vertical boundary edges. At most \(4t\) of the
full-cell boundary edges meet mixed cells. Every remaining edge
joins a full cell to an empty cell and gives a block boundary
edge. The total is at least \(2t+L/2-4t\ge L/4\).

Take two copies of the block. In each, remove an edge of one
cell's 4-cycle, and join the copies by swapping the two right
endpoints of these edges in the bipartition. Each block remains
connected because its removed edge lies on a cycle. The joined
graph is connected, cubic and bipartite. Start from the proper
bipartition with one entire block reversed. Its only two
monochromatic edges are the new cross edges.

There are only two proper two-colorings of the joined graph.
Relative to the starting assignment, either proper coloring
reverses all vertices of one of the two blocks. During any swap
sequence that reaches it, the set of changed vertices in that
block first crosses half the block at size \(2L^2\) or
\(2L^2+1\), because a swap changes the size by at most two.
Every internal edge crossing that set is monochromatic at that
step. The deleted edge can reduce the boundary count by at most
one, so the total Hall deficiency at that step is at least
\(L/4-1\). This gives an unbounded required increase from the
initial deficiency of two, even though a feasible partition exists.

### Group repair by cuts in the cubic graph model

For an initial partition, call an edge good if it is bichromatic
and bad if it is monochromatic. Changing the side of every vertex
in a set \(U\) toggles the status of exactly the edges crossing
\(U\). The new total Hall deficiency equals the number of good
edges crossing \(U\) plus the number of bad edges that do not
cross \(U\).

If there are \(d\) bad edges, enumerate the change decisions on
their at most \(2d\) endpoints. In one such assignment the
contribution of the bad edges is fixed. The remaining objective
is an ordinary minimum cut on the graph of good edges, with the
fixed changed and unchanged vertices pinned to opposite terminals.
This computes the minimum total deficiency over all group changes
using at most \(2^{2d}\) cuts. The computation permits either
side to change size. A zero-deficiency result is automatically
balanced because every edge of the cubic graph then crosses the
new partition. For positive optimal deficiency the same argument
does not ensure balance.

In the joined torus construction, deleting the two bad edges
leaves the two internally connected blocks. Changing one entire
block crosses both bad edges and no good edges, so a group change
repairs the partition in one step. More generally, a zero-cost
change in the good-edge graph is a union of its connected
components. Contracting those components and enforcing opposite
change decisions across the bad edges gives precisely the
zero-deficiency test. In the cubic graph model this is equivalent
to testing bipartiteness, and works even when the initial
assignment has many bad edges.

### A cubic multigraph encodes a choice of matching incidences

When the layer pairs differ, choose two port incidences at every
core and require that each layer-label vertex is chosen exactly
once. Call such a choice a factor. A factor always exists, and the
whole incidence graph decomposes into three factors. Split each
degree-six core into two vertices of degree three by distributing
its six edges in groups of three. The resulting cubic bipartite
graph decomposes into three perfect matchings by Hall's theorem
and successive deletion. Rejoin the split cores in each matching.

Each factor defines a cubic multigraph on the private labels. A
core contributes one edge joining the labels of its two selected
incidences, allowing a loop if those incidences use the same label
in different layers. Every label has one selected incidence in
each of the three layers, so its degree is three, counting a loop
twice. The factor can be split into two covering matchings exactly
when its multigraph is bipartite. A bipartition chooses one
incidence per core for each side, and every layer-label vertex is
used only once. Conversely, two covering matchings in a feasible
partition are disjoint and use all layer-label vertices, by
balance and equal cardinality. Their union is a factor whose
multigraph is bipartite.

Thus a two-color outside extension is equivalent to finding a
factor whose multigraph is bipartite. Once a bipartite factor is
fixed, its connected components are precisely the sets that can
independently trade sides while retaining those selected incidence
pairs. Each component is balanced by cubic regularity. To find the
feasible assignment nearest any starting assignment in Hamming
distance for this factor, orient each component to whichever of
its two bipartitions changes fewer labels.

A finite screen sampled 100 completions each on 6, 8 and 10
outside labels. For each completion it used one split of each
core and one decomposition into three factors. At least one of
the three factors was bipartite in 25, 17 and 6 cases, respectively.
The outcomes depend on the chosen decomposition. A failed
decomposition leaves open whether another factor is bipartite.

### Finding the best factor for a fixed partition

For a fixed balanced partition, a factor can be chosen to minimize
its number of monochromatic edges by integral minimum-cost flow.
Give each layer-label vertex one unit of supply and each core a
demand of two. Route a unit from a layer-label vertex only to a
core incident to it, entering through the channels for its side
of the partition. Give each side at each core two channels of
capacity one, with costs zero and one, respectively. If the two
units come from opposite sides, both can take a free channel. If
they come from the same side, one pays. Thus the optimum cost is
exactly the minimum number of monochromatic edges over factors.
In the residual network a negative-cost cycle gives an improving
change without violating the incidence counts. Absence of such a
cycle certifies optimality for that partition.

The optimum is at least twice the larger of the two maximum Hall
deficiencies. Indeed, a balanced partition contributes equally
many incidences from each side. In any factor this forces the
counts of monochromatic cores on the two sides to be equal, and
the number of cores with no representative from a given side
is at least that side's Hall deficiency.

The bound was attained in 1,000 sampled balanced partitions on
six through twelve outside labels. It can be strict. Take two
disjoint copies of the alternating-chain construction above at
\(k=3\), with the sides interchanged in the second copy. The
maximum Hall deficiencies add over components, yielding one on
each side. Each component has a balanced partition of its own,
so any factor contributes at least two monochromatic edges
within each copy. The flow computation attains two in each
copy, giving optimum four for the union. Separate Hall
deficiencies can therefore understate the best factor cost.

### Alternating exact optimizations can stall

Alternately minimizing over factors and over balanced partitions
can stop at positive cost even on a completion with a two-color
outside extension. Here is a six-label, nine-core example.

| Layer | Replacement pairs in core order |
| --- | --- |
| First | 13, 15, 02, 14, 23, 05, 20, 43, 54 |
| Second | 31, 51, 54, 03, 12, 04, 54, 02, 32 |
| Third | 54, 54, 01, 01, 12, 30, 52, 32, 43 |

The two columns below give factors as pairs of two-digit
layer-label incidences, using layer numbers 1 through 3.
Each column selects each layer-label vertex exactly once.

| Core | Positive-cost factor | Zero-cost factor |
| --- | --- | --- |
| 0 | 21, 23 | 21, 23 |
| 1 | 15, 35 | 11, 35 |
| 2 | 31, 12 | 24, 30 |
| 3 | 11, 20 | 14, 31 |
| 4 | 13, 32 | 13, 32 |
| 5 | 30, 24 | 10, 15 |
| 6 | 25, 10 | 12, 25 |
| 7 | 14, 33 | 20, 33 |
| 8 | 34, 22 | 22, 34 |

Take outside side \(\{0,2,3\}\). Core 1 has no incidence from
that side, so any factor has a monochromatic core on the other
side. Balance forces at least one monochromatic core on each
side. The first factor attains this bound of two. In the reverse
optimization, the first factor has a loop at label 5 and a
triangle on labels 1, 2 and 3. Every partition makes at least
one edge from each of these monochromatic, so the same side
\(\{0,2,3\}\) is also optimal for that factor. Neither exact
optimization can strictly improve the pair. The second factor
has cost zero for the side \(\{0,1,2\}\).

Minimum-cost flow and exhaustive enumeration of the ten balanced
partitions up to swapping sides confirmed the two optima. The
example concerns strict improvement. Finding a path through
equal-cost factors or partitions remains a separate question.

### Two equal-cost incidence exchanges escape the fixed point

In the preceding example, exchange incidences `15` and `34`
between cores 1 and 8. Then exchange `12` and `10` between
cores 2 and 6. Every exchanged incidence is available at its
new core, and each exchange is a four-edge alternating cycle
in the incidence graph. The labels in the first exchange both
belong to the complement of \(\{0,2,3\}\), and those in the
second both belong to \(\{0,2,3\}\). The cost stays two
throughout. The resulting factor in core order is
`21 23 | 34 35 | 31 10 | 11 20 | 13 32 | 30 24 | 25 12 | 14 33 | 15 22`.
It has cost zero for the partition with side \(\{0,3,5\}\).

Enumerating factors by choosing two unused incidences at each
core gives 100,701 factors. For the starting side, 10,463 have
the minimum cost two, and 550 of these have cost zero for
another balanced partition. Every such factor differs from the
original by at least four replaced incidences. The two
exchanges attain that minimum. Enumerating all ten balanced
partitions up to swapping sides also confirmed that the
original factor has no other best partition.

### Exact test for a bounded-cost repair

For a balanced partition \(P\), write \(c_P(F)\) for the cost of
factor \(F\). At fixed \(P\), take any two factors of cost at
most \(B\) and route their flows through the cheapest eligible
channels. The difference of the two flows decomposes into
integral cycles in the residual network of the starting flow.
Perform the cycles of nonpositive cost first, followed by the
positive-cost cycles. Each step is feasible because the cycles
use only the changes prescribed by the target flow, in the
prescribed direction. The total flow cost first falls and then
rises, so it never exceeds the larger endpoint cost. The
corresponding factor cost is at most the flow cost, since a
routing may pay for a channel even when a free one is available.
Thus every two factors at fixed \(P\) with cost at most \(B\)
can be connected under that ceiling by residual-cycle changes.

For two balanced partitions define
\[
w(P,Q)=\min_F \max\{c_P(F),c_Q(F)\}.
\]
Join \(P\) and \(Q\) whenever \(w(P,Q)\le B\). The diagonal
\(w(P,P)\) is the lowest cost for \(P\). A path from \(P\) to a
partition of diagonal value zero exists exactly when a repair
can stay at or below cost \(B\), using arbitrary balanced
repartitioning of a fixed factor and residual-cycle changes of
a fixed partition. In one direction, each repartitioning step
supplies a common factor. In the other, choose a common factor
on each successive edge and connect it to the previous one
while keeping the current partition fixed. The same argument
connects any starting factor of cost at most \(B\) to the factor
for the first edge, and at the end connects to a zero-cost
factor.

For six outside labels there are ten balanced partitions up
to swapping sides. An exact screen enumerated all factors of
each of 500 stub-shuffled completions with six outside labels
and computed every entry of the threshold matrix. In every
sample that had a zero-cost factor, each starting partition
could reach a zero-cost partition using its own diagonal
value as the ceiling. This tests a fixed ceiling. A repair can
fall below that ceiling and rise again within it.

### Testing a shared factor by integer programming

For two fixed partitions and a fixed ceiling, introduce a binary
variable for each unordered pair of port incidences at each core.
Require one selected pair per core and one selected occurrence
of each layer-label vertex across all pairs. Mark a variable
with cost one in a partition if its two labels lie on the same
side. Two linear inequalities bound the two costs by the
common ceiling. This tests exactly one edge of the partition
threshold graph. Every feasible vector can be checked directly
as a factor without relying on the solver's arithmetic.

Across 25 stub-shuffled completions with eight outside labels and
eight with ten, the Hall tests found a zero-cost partition in
every completion. All 579 balanced starting partitions of
positive minimum cost shared a factor with a zero-cost partition
under the starting ceiling. The counts were 230 and 349 at the
two sizes. In a separate check of the first ten eight-label
samples, all 84 positive-cost starts shared a factor whose cost
at the destination was itself zero.

For a sharper test when \(P\) and \(Q\) differ by swapping
labels \(a,b\), restrict the factor to be zero-cost at \(Q\).
Then it is simply a pair of independent covering matchings at
\(Q\). Changing to \(P\) makes a core monochromatic exactly
when its chosen pair contains precisely one of \(a,b\). Each
of those labels occurs three times in the factor. The cost at
\(P\) is therefore \(6-2h\), where \(h\) counts cores whose
selected pair contains both. The maximum possible \(h\) can
be found by testing candidate sets of at most three cores.
For each set, require its cores to be matched to the three
layer vertices of \(a\) in one matching and those of \(b\)
in the other. The tests remain independent and polynomial in
the number of cores. This gives an exact test of the stronger
one-step repair for partitions one label swap apart.

### A direct repair can require more than one label swap

Consider this eight-label completion.

| Layer | Replacement pairs in core order |
| --- | --- |
| First | 03, 13, 06, 45, 10, 25, 43, 17, 42, 62, 67, 57 |
| Second | 67, 53, 46, 32, 51, 26, 31, 74, 50, 04, 02, 17 |
| Third | 73, 53, 40, 41, 52, 21, 53, 06, 72, 06, 46, 71 |

Take the starting side \(P=\{0,4,6,7\}\). Core 1 has all
incidences outside \(P\), so the starting factor cost is at
least two by balance. Exact matching tests found the following
six feasible neighbors of this side. The second column gives
the smallest cost at \(P\) of a factor of cost zero at that
neighbor. It was computed by the common-core matching test.

| Neighbor side | Minimum cost at \(P\) |
| --- | --- |
| \(\{0,1,4,7\}\) | 4 |
| \(\{0,1,6,7\}\) | 4 |
| \(\{0,4,5,7\}\) | 4 |
| \(\{0,5,6,7\}\) | 4 |
| \(\{1,4,6,7\}\) | 6 |
| \(\{4,5,6,7\}\) | 4 |

The factor below has cost two at \(P\) and zero at
\(\{0,1,3,6\}\), which differs from \(P\) by two swaps.
It also certifies that the starting minimum is two. The
entries use the layer-label notation above.

`27 33 | 13 25 | 24 30 | 34 31 | 10 35 | 15 26 | 14 23 | 11 17 | 20 32 | 16 12 | 22 36 | 21 37`

Thus a single repartitioning step directly to a zero-cost
factor under the starting ceiling is possible, but no
destination one swap away has that property.

### The direct repair distance is unbounded on connected completions

Take \(r\) copies of the eight-label completion, with distinct
labels in each. In the first-layer pair of core 0 in each copy,
replace label 0 by label 0 of the next copy, cyclically. This
preserves the occurrence counts and does not change any pair
chosen in the displayed factor. Within each copy the selected
pairs alone connect its eight labels, as is directly checked
from the factor. The changed pairs connect consecutive copies,
so the resulting completion is connected.

Use the starting side in each copy. Core 1 in every copy
still has all its incidences outside that side. There must be
at least \(r\) monochromatic cores on the complement, hence at
least \(r\) on each side by balance. The displayed factor in
each copy attains cost \(2r\) globally and has cost zero for the
union of the displayed destination sides, at swap distance
\(2r\). Any feasible destination must move a label from the
complement to the starting side at each core 1. Those label
sets lie in distinct copies, so at least \(r\) swaps are needed
to reach any feasible destination.

There is also a constant-starting-cost example in the model
with identical layer pairs. In the joined torus graph above,
every feasible outside partition is a proper bipartition of
the connected cubic graph, by the Hall deficiency formula.
Starting with one block reversed, reaching either proper
partition changes all \(4L^2\) labels of one block. The swap
distance is exactly \(2L^2\). A shared factor attains the
starting minimum cost two and has cost zero at that destination.
To construct it, assign the three graph edges at each label to
distinct layers, independently at each label. Each edge's core
selects the two incidences prescribed at its endpoints. This
uses every layer-label vertex exactly once. Its multigraph is
the original graph, so its cost is exactly the number of
monochromatic edges in either partition.

### Three reserved colors from a decomposition into factors

Decompose the incidence graph into three factors, one for each
outside color. Each factor supplies two incidences per core and
uses every layer-label vertex exactly once. For color \(c\),
require that no selected pair in its factor has both labels
colored \(c\). In the cubic multigraph of that factor, this says
the labels assigned color \(c\) must form an independent set,
with a loop excluding its label from that class.

The condition suffices for a full extension. At every core
choose an incidence whose outside label avoids \(c\) from the
factor for \(c\). These edges are a covering matching because
the factor uses each layer-label vertex only once. The three
matchings are disjoint because their factors are disjoint.
After assigning the three reserved colors the residual graph
has degree three on the core side and at most three on the
layer-label side. Its edges take the other three colors by
bipartite edge coloring.

For one chosen decomposition per sample, exhaustive assignment
of three available colors to all outside labels found a
certificate in 64 of 100 completions on six labels, 68 of 100
on eight, and 81 of 100 on ten. Each successful assignment was
checked against the three matchings. A failed decomposition
leaves open other decompositions and other ways to obtain the
three matchings.

Retrying the 87 failed samples with new random splits of their
cores found a three-factor certificate for every sample. The
largest number of additional decompositions tried before success
was seven. An independent integer program for full six-coloring
also found a coloring with at most three outside colors in
all 87 cases, and the witnesses were checked against every graph
edge. This comparison concerns the sampled completions. The
identical-pairing construction based on \(K_4\) still requires
four outside colors.

The factor certificate can also reserve four colors. Assign two
reserved colors to the first factor and one to each of the
other two. In the first factor require that neither of its two
designated colors occurs at both labels of any selected pair.
The pair can then be assigned those two colors bijectively
while avoiding the outside colors. In each other factor choose
one incidence as before, requiring that the designated color
does not occur at both labels of a pair. This chooses a covering
matching for each of the four colors. The first factor uses
every layer-label vertex exactly once, so every such vertex
loses at least one edge. The residual incidence graph therefore
has maximum degree two on both sides and takes the last two
colors.

### A single layer switch removes the K4 four-color obstruction

Start from six cores in order `01, 02, 03, 12, 13, 23`, with
that list used in all three layers. Exchange one replacement
label between two distinct pairs in the third layer, preserving
distinct entries in each pair and changing the pair list.
Every such switch admits a full coloring with three outside
colors. Up to renaming the four labels and the corresponding
cores, the switch uses either intersecting or disjoint pairs:

| Third-layer pairs | Core colors in core order | Outside colors |
| --- | --- | --- |
| 02, 01, 03, 12, 13, 23 | `201543 / 154320 / 405213 / 130245 / 453012 / 234510` | `0201` |
| 12, 02, 03, 12, 13, 03 | `135240 / 324015 / 201534 / 204513 / 531420 / 312045` | `0012` |

For intersecting pairs the only nontrivial legal switch exchanges
the two noncommon labels. For disjoint pairs, interchanging
endpoints within either initial pair maps every choice of
exchanged labels to the displayed case. In the intersecting
case the unmodified cores for 12, 13 and 23 still force three
outside colors. In the disjoint case the four unmodified cores
force the sides to be \(\{0,1\}\) and its complement. That
partition extends. The two covering matchings, in core order
with the layer-label notation above, are
`11,10,20,31,21,30` and `32,22,33,12,23,13`.

An integer-programming screen verified full colorings for all
24 nontrivial labeled switches. It also checked the unswitched
completion, whose identical pairs force four outside colors.
The four-color factor certificate succeeded on all 25 inputs,
including the unswitched one.

### Cyclic connections of K4 blocks admit exactly three outside colors

Take \(r\ge2\) copies of the six-core K4 construction. In the
first layer at core 01 in each block, send its port labeled 0
to label 0 of the next block, cyclically. This gives a connected
completion and preserves all layer-label degrees. In each block
the five untouched cores force the inequalities of \(K_4-01\).
Thus at least three outside colors are needed. With three
colors, labels 0 and 1 of each block must share a color. The
five unchanged ports of core 01 then all forbid that color,
so the outgoing port must take it. Consequently consecutive
blocks must give their merged pair different colors.

This cycle condition is sufficient. Choose any proper
three-coloring of the block cycle (for two blocks use two
different colors). In a block, use the following template in
core order, with outside colors `0021`.

`053412 | 542130 | 341025 | 302514 | 251430 | 104532`

The outgoing port is the first entry of the first core and
has color 0. The incoming port meets label 0 in layer one,
where the two remaining local ports have colors 5 and 3
and the outside label has color 0. It can therefore take
color 1. Within each block, permute the first three colors
so that template color 0 becomes the chosen block color
and template color 1 becomes the preceding block's color.
The outgoing port then has exactly the color expected by
the receiving block. The internal checks are unaffected
by the permutation. Full colorings from this construction
were verified for cycle lengths 2 through 40.

### Independent routings in all three layers

The cyclic construction admits a broader template. In each
layer \(d\), route the label-0 port of core 01 in each block
to the label 0 of another block according to a permutation
\(\pi_d\) of the blocks. Fixed points are allowed in layers
two and three. If \(\pi_1\) has no fixed points, the completion
needs exactly three outside colors, regardless of the other
two permutations. The five unmodified cores in every block
still require at least three.

Properly color the cycles of \(\pi_1\) with three colors.
Use this coloring of the blocks to permute the first three
colors of the following template. In the block at \(j\), send
template color 0 to the color of \(j\), and template color 1
to the color of \(\pi_1^{-1}(j)\). Send template color 2 to
the remaining outside color, leaving colors 3, 4 and 5 fixed.

`053241 | 541032 | 204153 | 124350 | 341520 | 012345`

The outside colors before permutation are `0012`. The three
outgoing ports at core 01 have template colors 0, 3 and 4,
respectively. The first-layer incoming port must take a
different color from the local label-0 outside vertex and
the two retained ports there, whose colors are 0, 5 and 2.
It arrives with template color 1. In layer two the corresponding
local colors are 0, 1 and 4, leaving room for the incoming
color 3. In layer three they are 0, 3 and 5, leaving room
for incoming color 4. These checks hold also for a fixed point
of \(\pi_2\) or \(\pi_3\), where the outgoing and incoming
port are the same edge.

Full colorings from the three-layer template were verified
on 48 routed completions with 2 through 25 blocks and varied
permutations in layers two and three. A separate two-layer
template was verified on 240 instances over the same sizes.

### The fixed points can occur in every routing

For the same three-permutation construction, suppose each block
is moved by at least one of the permutations. Choose one such
layer at each block and call its outgoing route active. There
is one active arrow out of every block and no active loop.
Every block has at most three active predecessors because
each layer is a permutation.

Give the blocks three colors so that an active arrow always
joins different colors, and so that three active predecessors
of any block are never all the same color. To construct this
coloring, first properly color each directed cycle. Then
color the trees feeding the cycles, from parents toward their
children. If a parent has three predecessors, at most one
has already been colored on its cycle. The other predecessors
can use the two available colors distinct from the parent so
that the three are not all the same.

At each block send its block color through the active layer
and send color \(3+d\) through each inactive layer \(d\),
numbering the layers from zero. An incoming color is either
the designated high color of its layer or one of the two
low colors different from the block color. The three
incoming colors cannot all be the same low color.

Order the template layers with the active layer first and
the other two in either order. The template below has outside
colors `0012` and outgoing colors `045` in template order.

`034251 | 541032 | 253140 | 124350 | 541023 | 012345`

The admissible incoming template colors are respectively
\(\{1,3\}\), \(\{2,4\}\) and \(\{1,2,5\}\), by inspection
of the two retained ports and the outside vertex at each
receiving layer-label position. Map the template high colors
to the designated high colors of the actual layers. Map
template color 0 to the block color. If the first incoming
color is low, name it template color 1. At least one of the
other two incoming colors is high or the opposite low color.
Order that layer second. If the first incoming color is high,
either order is possible, and template color 2 can be chosen
to match the second incoming color if it is low. This
satisfies all three incoming lists and preserves the required
outgoing colors.

Thus every connected construction of this form with at least
two blocks needs exactly three outside colors, even when
each permutation has fixed points. A block fixed by all
three permutations is isolated and retains the original
four-color obstruction. The template was checked by verifying
full colorings on 105 sampled mixed-routing completions
where every permutation has a fixed point and no block is
fixed by all three.

### Joining two K4 blocks through two different cores

Take two K4 blocks, with local core names
`01, 02, 03, 12, 13, 23`. In layer one, exchange the label-0
ports of their two core-01 cliques. Then exchange one port
from each block again in a common layer, using a core other
than 01 in each block. There are ten possible ports per block
for the second exchange. The second layer and third layer
choices are equivalent by symmetry, so it suffices to check
200 joins.

Every join in this screen extends with at most three outside
colors. For each join an integer program selected three
disjoint covering matchings and an outside assignment. The
integral solutions were checked directly against the incidence
counts and outside exclusions. The remaining maximum
port degree is three, so the reserved matchings certify
extension by bipartite edge coloring.

Exactly eight joins admit two outside colors, four for each
layer choice. Necessity follows because the four untouched
cores in each block force their corresponding K4 edges to
cross the outside partition. The two changed pairs in a
block must be disjoint, or the untouched edges contain a
triangle. Thus the second exchange must be at core 23 of
both blocks. For sufficiency, swap the local names 2 and 3
independently in each block so the exchanged ports both have
local label 2. Number the second block's labels 4 through 7
and take the side \(\{0,1,6,7\}\). The following covering
matchings use the same layer-label notation as above, listing
the first block's six cores before the second block's six.

| Layer of second exchange | First side | Second side |
| --- | --- | --- |
| First | `11 20 30 31 21 16 10 36 37 26 27 17` | `14 32 33 22 23 13 35 34 24 25 15 12` |
| Second | `11 20 30 31 21 26 10 36 37 16 27 17` | `14 32 33 12 23 13 35 34 24 25 15 22` |

An independent exhaustive test of the 35 balanced partitions
up to swapping sides confirmed the eight two-color cases.
The remaining 192 joins require exactly three outside colors.

### Multi-block joins with forced inequalities in the matching search

For a fixed palette of three outside colors, put one binary
variable on each label-color assignment and on each port-color
assignment for a reserved color. Each outside label and each
core-color pair must be assigned once. A port can take at
most one reserved color. For each layer-label vertex and
reserved color, the sum of its port assignments and its
outside label assignment is at most one. These constraints
are equivalent to three disjoint covering matchings with
the required outside exclusions.

If a core uses only two outside labels over all its ports,
the outside colors of those labels must differ. Otherwise
that core has no port eligible for their common color. Adding
these inequalities directly to the search gives it the
constraints from all intact K4 cores before it assigns any
port colors.

The screen tested 108 connected joins on three, four and six
K4 blocks, twelve for each combination of block count and
path, cycle or complete joining graph. Each edge of the
joining graph specifies a cross-block exchange of two ports
in a common layer. The screen chose the layers and ports
by a fixed-seed shuffle, never reusing an exchanged port.
Every completion admitted three reserved covering matchings.
All returned assignments were checked against the exact
integer constraints, and the residual degree bound gives
full six-color extensions with at most three outside colors.

### Cyclic joins at intersecting cores

In each K4 block, touch only cores 01 and 02. Exchange a port
of core 01 in block \(j\) with a port of core 02 in block
\(j+1\), using the same layer for both ports of each exchange.
The layer and pair position may vary independently at each
join. The intact cores 12, 13 and 23 force labels 1, 2 and
3 to use distinct outside colors. Core 03 then forces 0
to repeat the color of either 1 or 2 if only three are used.

Either repeat choice makes exactly one touched core require
its exchanged port to carry the repeated color. Its five
untouched ports all forbid that color. The outside label
at the other end of the exchanged port must therefore
differ in color from the repeated pair. These specific
inequality constraints can always be met on their own,
regardless of the repeat choice in each block. Draw one
directed arrow from each block to the block donating the
relevant port label. It prohibits one equality between
two particular local color classes at the ends. In every
induced multigraph the number of arrows is at most the
number of vertices, so it has a vertex of degree at most
two, counting mutual arrows twice. Delete such vertices
and assign local permutations of the three colors in reverse
order. Each imposed inequality forbids two of the six
permutations, leaving a choice after both restrictions.

The resulting outside assignment handles those forced
inequalities. Completing the reserved matchings remains
an additional constraint. Exact integer certificates for
all three reserved matchings were found in all 48 sampled
cycles of lengths 3, 4, 6 and 8. The intact triangle forces
three outside colors in every sample, so the certificates
attain the minimum.

### Six-colorability from a loop-free factor decomposition

A single loop-free decomposition into three factors suffices
for a six-coloring of the entire completion in the independent
outside model. Give the factors the disjoint two-color palettes
\(\{0,1\},\{2,3\},\{4,5\}\). Make an auxiliary graph with
six vertices \((u,c)\) for each outside label \(u\), one for
each possible color. For each pair \(uv\) in a factor and
each color \(c\) in its palette, join \((u,c)\) to \((v,c)\).
Each factor has degree three on the outside labels, so the
auxiliary graph has maximum degree at most three after
discarding parallel edges. Haxell's independent transversal
theorem gives one choice per label, since each part has
six vertices. [Haxell's theorem](https://doi.org/10.1017/S0963548301004758)

At each core, the two outside labels of a factor's selected
pair cannot both have the same color from that factor's
palette. Therefore the two selected ports can take that
palette bijectively and avoid their respective outside
neighbors. The palettes are disjoint at the core. Each
layer-label vertex meets exactly one edge per factor, so its
three port colors are also distinct. This gives a six-coloring.

A loop-free decomposition always exists if no core has
private-label multiplicities \((2,2,2)\) across its six
ports. Every label occurs at most three times in a core.
Except for \((2,2,2)\), its multiplicity groups can be put
in two groups of size three without splitting any label.
Use those as the two core clones in the cubic bipartite
graph and decompose into three perfect matchings. A factor
takes one port from each clone at a core, so its two private
labels are distinct.

This proves six-colorability for the whole subclass
without a search or a bound on its size. A computational
check also constructed and verified full six-colorings
from these decompositions for all 241 qualifying inputs
in 300 stub-shuffled samples with six, eight or ten
outside labels.

### A flow gives loop-free factors for every independent-outside completion in this model

The restriction on multiplicities in the previous construction
can be removed. Suppose \(r\) factors remain to be extracted.
The remaining incidence graph has degree \(2r\) at every core
and degree at most \(r\) at every layer-label vertex. Group
the remaining ports at a core by their outside neighbor.
Each group has size at most \(r\). Initially these invariants
hold for \(r=3\): an outside vertex has at most one label in
each layer, and a core has distinct ports within each layer.
For a port with no outside neighbor one may use a separate
dummy label.

To extract one factor, route a flow from a source to each
layer-label vertex, then through the remaining incidence
edges to the corresponding groups at the cores, and finally
through the cores to a sink. The source-to-layer-label and
group-to-core edges have capacity one. Give either of these
edges lower bound one when its layer-label vertex or group
has size or degree exactly \(r\). The incidence edges have
capacity one, and each core-to-sink edge carries exactly
two units.

Sending \(1/r\) along every remaining incidence is feasible.
It saturates the mandatory edges, respects the capacities
and sends two units from each core. Integral flow with
integer lower and upper bounds gives an integral selection.
It takes two incidences per core, at most one per group and
at most one per layer-label vertex. Removing it leaves the
invariants for \(r-1\), because every group and vertex at
the old maximum loses one. Iteration gives three factors,
with different labels in every selected pair. The auxiliary
graph and independent transversal argument from the preceding
section give a six-coloring. Dummy labels impose extra
constraints only and can be discarded after coloring.

Thus the entire model with an independent outside set and
at most one outside neighbor per port is six-colorable,
including cores with multiplicities \((2,2,2)\). The flow
decomposition and full coloring were independently checked
on 500 regular stub-shuffled inputs with four through twelve
outside labels. Of these, 118 had a \((2,2,2)\) core. The
checks also covered a constructed input with three such cores.

### Palette constraints with adjacent outside vertices

Fix a decomposition of the port incidences into three factors
and give each factor a separate two-color palette. First
suppose each factor meets a layer-label vertex at most once.
For a core's two ports in a factor, let \(P,Q\) be their
respective sets of outside neighbors and let \(a,b\) be the
palette colors. The pair can be colored exactly when neither
\(P\) nor \(Q\) uses both \(a\) and \(b\), and the two sets do
not both use the same palette color. This gives an exact
independent-transversal formulation for the fixed decomposition:

- For each outside edge, forbid assigning its endpoints the
  same color.
- Within either neighbor set, forbid assigning two vertices
  the two different palette colors.
- Between the sets, forbid assigning two vertices the same
  palette color. If a single vertex belongs to both sets,
  delete both palette choices for that vertex.

Create one part of choices per outside vertex. The forbidden
pairs are edges between choices, so an independent transversal
is precisely an outside assignment that extends with these
palettes. Multiple outside neighbors can increase degrees
beyond three or shrink a part below six. The independent-case
application of Haxell's degree bound therefore no longer
follows automatically.

There is also a version that allows four ports at a layer-label
vertex. Split each degree-six core into two triples, and split
each layer-label vertex of degree four into two vertices of
degree at most three. A three-edge-coloring of the split
bipartite graph partitions the incidences into three factors.
After rejoining, each factor has degree two at each core
and degree at most two at each layer-label vertex.

The connected components of a factor now are paths and even
cycles. Within each there are exactly two ways to alternate
the palette on its edges. For each of those two ways, collect
the outside color choices that forbid it. A choice lying in
both collections is deleted. Otherwise add an auxiliary edge
between each pair of choices, from different outside vertices,
that forbids opposite ways. Together with the ordinary outside
adjacency constraints, this is again an exact independent
transversal test for extending through the fixed palettes.

The pair test was checked against direct palette assignment
for the tested decompositions of 100 completions with a
four-vertex outside path and 100 with an outside triangle and
an isolated vertex. All 200 obtained a palette certificate
within ten decompositions. The component version was checked
on 30 decompositions of the earlier outside 4-cycle example,
which has degree-four layer-label vertices. Every tested
decomposition admitted a palette certificate there.

### A fixed palette decomposition can fail

Use six cores and the same outside 4-cycle
`666, 777, 667, 776`, labeled \(u_0,\ldots,u_3\) in that
order. Use these port pairs.

| Layer | Replacement pairs in core order |
| --- | --- |
| First | 79, 68, 89, 89, 78, 69 |
| Second | 78, 78, 89, 89, 69, 69 |
| Third | 89, 89, 79, 68, 79, 68 |

The following fixed decomposition uses the layer-label notation.
Each factor has degree two at each core and degree at most two
at each layer-label vertex.

| Factor palette | Selected incidence pairs in core order |
| --- | --- |
| \(\{0,1\}\) | `19 28 / 16 38 / 29 39 / 18 36 / 17 18 / 29 38` |
| \(\{2,3\}\) | `17 27 / 18 39 / 28 37 / 19 38 / 29 39 / 16 26` |
| \(\{4,5\}\) | `38 39 / 27 28 / 18 19 / 28 29 / 26 37 / 19 36` |

The exact component tests leave the lists
\(\{0,1,4,5\},\{0,1,4,5\},\{0,1\},\{4,5\}\) for the four
outside vertices. Swapping the two names within either
palette preserves the constraints, so assume \(u_2\) has
color 0 and \(u_3\) has color 4. Both are adjacent to
\(u_0\), leaving it only colors 1 and 5. The first factor
forbids simultaneously assigning \(u_0\) color 1 and
\(u_2\) color 0. The third factor forbids simultaneously
assigning \(u_0\) color 5 and \(u_3\) color 4. Thus there
is no extension through these fixed palettes, even though
every outside vertex has a nonempty list.

A full six-coloring of the completion, in the usual core,
layer and increasing-label order followed by the outside
vertices, is
`153024 | 542310 | 304152 | 145230 | 201543 | 132054 | 0034`.
The original triple adjacencies independently verify it.

### A two-incidence exchange repairs the fixed palette obstruction

Keep the completion of the preceding example. At core 0,
exchange the factor assignments of incidences `19` and
`17`. The two affected rows of the decomposition at that
core become `17 28` for palette \(\{0,1\}\) and `19 27`
for palette \(\{2,3\}\). The degrees at cores are unchanged.
At each endpoint layer-label vertex the receiving factor has
room for the transferred incidence.

The repaired decomposition permits eight named outside
assignments. One explicit full coloring, in the same order
as above, is
`023145 | 134502 | 453120 | 134502 | 105243 | 342051 | 4502`.
Its colors use the prescribed palette at every incidence,
and an independent check verified every adjacency against
the original triples.

There are 50 valid ways in this decomposition to transpose
the factors of two incidences at a single core while keeping
layer-label degree at most two. Exact component tests found
that 26 admit a full palette coloring. The exhibited repair
changes the minimum possible number of incidence assignments.
Changing just one would violate the requirement of two
incidences per factor at its core.

More generally, in the union of two factors, one can transfer
incidences along an alternating trail. A closed alternating
trail preserves the degrees of both factors at all vertices.
An open trail with endpoints on the layer-label side preserves
the degrees at cores and at its interior vertices. It is
valid if each receiving factor has spare degree at its
endpoint. The exhibited single-core exchange is an open
trail of two edges.

### The number of single-core exchanges can grow without bound

Take \(r\ge2\) copies of the displayed four-cycle obstruction
with disjoint label sets. In every copy, redirect the
first-layer port `19` of core 0 to the label 9 of the next
copy, cyclically. This preserves the layer counts, and the
resulting completion is connected. Keep every incidence in
its original factor. The redirected port is in the first
factor, where layer-one label 9 has degree one. That label
has no outside neighbor in any copy.

In any palette-compatible decomposition, at least one core
in every copy must change its factor assignments. Suppose
all the core assignments of one copy are unchanged. Restrict
a compatible coloring to that copy and return its redirected
port to the original label 9. There is no outside conflict
at the restored label. There is no same-factor conflict
either, because the port is the only one at that label in
its factor inside the copy. Other factors use disjoint
palettes. This recovers a coloring of the original failing
decomposition, a contradiction. Since every core must keep
two incidences per factor, a changed core has at least two
changed assignments. In particular every single-core repair
sequence takes at least \(r\) exchanges.

The bound is attained. At core 0 in each copy transpose
incidence `28` from the first factor with incidence `17`
from the second. The same template works in all copies:
`013245 | 135402 | 543120 | 135402 | 104253 | 352041 | 5402`.
The redirected port keeps the same color in every copy, so
replacing the local port at a receiving label by the incoming
copy does not change the colors meeting that label. Both
the minimum number of exchanges \(r\) and the minimum number
of changed incidence assignments \(2r\) are therefore exact.
The resulting full coloring and connectedness were checked
for rings of 2, 3, 7 and 12 copies.

For comparison, a screen of 5,000 shuffled six-core completions
with a single outside 4-cycle and one decomposition per sample
found 34 failing decompositions. Every one could be repaired
with a single-core exchange. This finite screen leaves open
whether a single outside 4-cycle can force a longer repair.

### Every core coloring extends across the six binary outside vertices

Consider the six outside triples on two labels in each layer
obtained by omitting one complementary pair from the binary
cube. Their adjacency graph is the complete graph on six
vertices with the three complementary pairs removed. Each
of the six outside layer-label vertices has degree three
within the outside subgraph, so exactly one core port meets
it in a regular completion. Call these six ports marked.

Any proper six-coloring of the core ports extends. Its six
marked colors forbid at most three colors at each outside
vertex. Let \(m\) be the number of distinct marked colors.
An unused color can be given to both members of any
complementary pair.

- If \(m\le3\), give the three complementary pairs three
  unused colors.
- If \(m=4\), color two pairs with the two unused colors.
  Both members of the remaining pair still have an allowed
  marked color, since each forbids at most three. They may
  choose the same color because they are nonadjacent.
- If \(m=5\), give one pair the unused color. Match the four
  remaining vertices to distinct allowed marked colors.
  Each list has size at least two. Three vertices cannot all
  have the same size-two list: their common set of three
  forbidden colors would include two colors that occur only
  once among the marked ports. Those two colors fix two
  different coordinates of a triple, allowing at most two
  vertices. Four lists have union of size at least four,
  since only the repeated marked color can be forbidden by
  more than three vertices. These are all the Hall conditions.
- If \(m=6\), match all six vertices to distinct allowed
  colors. Each list has size three. Any four or more vertices
  together allow every color, since each marked color is
  forbidden by exactly three outside vertices.

A core-port six-coloring exists by bipartite edge coloring
of the core-to-layer-label incidence graph. The argument
therefore proves six-colorability for this whole class,
and every valid palette decomposition also extends. It
explains why all 2,500 sampled decompositions in this class
passed the palette test. An independent exhaustive check
also considered all 203 equality patterns of the six
marked colors up to renaming and verified extension for
every pattern.

### Other binary boundary types

For a fixed binary outside set, the boundary at a layer-label
vertex consists of \(4-s\) core ports, where \(s\) is the
number of outside triples there. The colors within that
boundary group are distinct. Their only effect on the outside
is to remove those colors from the lists of its \(s\) vertices.

The [boundary checker](check-binary-boundary.py) enumerates
these color patterns up to renaming and uses a list-coloring
search on the outside graph. The cube automorphisms generated
by permuting the layers and flipping the two labels give
three types each for six and five outside triples. All six
vertex types extend every boundary pattern. For the six
vertex types with missing pairs at Hamming distances 1, 2
and 3 the pattern counts are respectively 114, 151 and 203.
All five patterns for seven outside triples also extend.
These are local extension checks, so they apply even if a
binary set of odd size is only one part of the outside graph.

For five triples, there are boundary colorings with no
extension in every symmetry type. In the type
`000,001,010,011,100`, the allowed lists can be
\[
\{1,2,3,5\},\ \{1,2,3\},\ \{1,2,5\},\ \{1,2\},\ \{3,5\}.
\]
All five vertices must receive different colors: the only
nonadjacent pair is `011,100`, and its lists are disjoint.
The union contains only four colors.

The obstruction occurs for an actual regular completion.
Use three cores and three private labels, numbered locally
from 0. Put the five binary triples above and `222` outside,
with the private labels understood to be distinct from all
core labels. In core order the replacement pairs are
`12,12,12` in layer one, `12,02,12` in layer two and
`02,12,12` in layer three. The proper core coloring
`013245 | 120543 | 230154` produces the lists above.
The full coloring `315042 | 034251 | 420513 | 021354`
shows that recoloring the cores can make the same completion
extend. Both witnesses were checked against the original
triple adjacencies.

### Two exchanges suffice in the three-core five-triple completions

Take any of the three binary outside types of size five and
add the isolated outside triple `222`. Use exactly three cores
and the three private labels \(0,1,2\), distinct from the core
labels. The [repair checker](check-five-binary-repair.cpp)
enumerates all port-pair lists satisfying the layer counts,
quotienting by simultaneous permutation of the cores. For each
completion it enumerates all proper core colorings, fixing the
first core's color order to remove global color renaming.
An exhaustive list-coloring check determines which of those
colorings extend to the six outside vertices.

Join two core colorings if one comes from the other by swapping
the colors on a connected component induced by two colors.
The checker searches backwards from all extendible colorings.
The following distances are exact in this exchange graph.

| Five outside triples | Completions | Distance 0 | Distance 1 | Distance 2 |
| --- | ---: | ---: | ---: | ---: |
| `000,001,010,011,100` | 2 | 30,966 | 52,218 | 432 |
| `000,001,010,100,111` | 5 | 106,412 | 185,936 | 4,536 |
| `000,001,010,101,110` | 5 | 111,334 | 181,806 | 3,744 |

All 677,384 normalized core colorings were reached. For an
explicit distance-two case of the first type, take layer pairs
`12,12,12` in the first layer and `02,12,12` in each of the
other two. The core coloring
`012345 | 103254 | 234501` has no outside extension and no
single exchange leading to an extension. In the middle core,
exchange 2 and 4 at its fourth and sixth vertices, then 2
and 3 at its third and sixth vertices. Each exchanged pair
is a whole two-color component at the time. This gives
`012345 | 102453 | 234501`, which extends with outside colors
`015332` in the order above followed by `222`.

### Boundary effects of a two-color exchange

In the bipartite core-to-layer-label incidence graph, the edges
of two colors form alternating paths and even cycles. Every
core has one edge of each of the six colors. It therefore
has degree two in the selected pair of colors and cannot be
a path endpoint.

At an interior vertex, exchanging the two colors leaves the
set of incident colors unchanged. Thus an exchange changes
the sets seen at the outside boundary only at the two
layer-label endpoints of a path. One endpoint loses the
first color and gains the second, while the other makes
the opposite replacement, since the path has even length.
A right endpoint with no outside neighbor produces no
boundary change. A cycle changes no outside list. Such
an exchange can still change which endpoints are joined
by a later exchange of a different color pair.

For larger completions, a screen used the same three
five-triple types with the isolated outside triple, and
added private labels with no outside occurrence as needed
to keep all layer counts four. For each size it shuffled
the port assignments of 300 completions, took one proper
core coloring per completion and searched in increasing
exchange distance for an outside extension.

| Cores | Distance 0 | Distance 1 | Distance 2 |
| --- | ---: | ---: | ---: |
| 5 | 93 | 204 | 3 |
| 7 | 107 | 189 | 4 |
| 9 | 119 | 178 | 3 |

All sampled colorings could still be repaired in at most
two exchanges. These are sample counts, while the three-core
screen above is exhaustive.

### The boundary alone never requires a third exchange in this class

Ignore internal alternating paths and allow any compatible
pairing of endpoints at the boundary. An abstract move
replaces a present color by an absent one at one group,
with its other endpoint unmarked, or makes opposite
replacements at two groups. Every real exchange projects
to one of these moves or leaves the boundary unchanged.

For a proposed proper coloring of the binary outside set,
count an obstruction whenever a group contains a port color
used on an outside vertex it meets. Each obstructing color
must be removed from its group. Conversely each can be
removed by one single-group replacement. The number of
outside vertices in a group plus its port count is four,
so there is always a replacement color among the six that
neither appears on a port there nor colors one of those
outside vertices. Minimizing this count over proper
outside colorings gives the exact number of individual
group replacements needed.

The boundary checker with `--repair` gives the following
counts up to renaming the six colors.

| Five outside triples | 0 replacements | 1 replacement | 2 replacements |
| --- | ---: | ---: | ---: |
| `000,001,010,011,100` | 6,600 | 60 | 0 |
| `000,001,010,100,111` | 9,828 | 896 | 16 |
| `000,001,010,101,110` | 10,414 | 318 | 8 |

An isolated outside vertex has three groups of three colors.
Among six colors, some color occurs in at most one group,
so at most one single-group replacement suffices for that
vertex. Its groups are disjoint from the binary boundary.
The only combined cases possibly needing more than two
abstract moves have one of the 24 binary states requiring
two replacements and an isolated vertex whose group union
is all six colors. There are 500 such isolated states up
to permuting its three groups. The checker exhausts these
12,000 combined states. Each requires exactly two abstract
moves, with one move transferring colors between two groups.

Thus the boundary lists alone cannot force a third exchange
in this class. Any larger lower bound for real exchanges
must use restrictions on how the alternating paths join
the layer-label vertices.

### Eleven cores can force a third exchange

For a fixed starting coloring, the abstract two-move bound
does not lift to actual alternating paths. Use eleven cores,
with private labels \(0,\ldots,6\) distinct from the core
labels, and the following port pairs.

| Layer | Replacement pairs in core order |
| --- | --- |
| First | 45, 24, 13, 46, 36, 03, 25, 45, 56, 23, 16 |
| Second | 24, 36, 45, 45, 26, 26, 13, 01, 35, 45, 36 |
| Third | 35, 34, 14, 01, 23, 35, 56, 56, 24, 26, 46 |

The outside triples are `000,001,010,100,111,222`.
Each layer-label occurs four times. Take the starting core
coloring, in core, layer and increasing-label order,
`534210 / 503241 / 035142 / 310245 / 150423 / 045123 / 042513 / 152340 / 102534 / 123045 / 134052`.

The abstract model can replace 0 by 2 at first-layer label
0, then transfer 0 and 2 between first-layer label 1 and
third-layer label 2. In the actual graph, the [witness
checker](check-three-exchange-witness.py) enumerates 83
distinct core colorings at distance one and 4,067 at
distance two. None extends. The following three actual
exchanges give a full coloring. Port numbers are zero-based
in the order above.

| Colors | Component |
| --- | --- |
| 0 and 1 | 4, 5, 12, 15, 30, 33, 36, 40, 54, 57, 60, 63 |
| 0 and 2 | 38, 40 |
| 1 and 3 | 1, 5, 30, 35, 48, 52 |

The final outside colors are `105323`. The checker verifies
each component at its exchange step and checks the final
coloring against the original triple adjacencies.

To find the example, an integer program imposed one of the
24 two-replacement binary boundary patterns and isolated
label groups whose union used all six colors. This targeted
search verified two-exchange repairs for 647 realizable
starts on three, five, seven and nine cores before finding
the distance-three start on eleven cores.

### Reserving a color away from three layer-label vertices

Let \(F\) be a set of at most three forbidden layer-label
vertices. There is a covering matching for a reserved color
avoiding \(F\), except when \(F\) consists of three vertices
on the degree-six side's opposite part of an isolated
\(K_{4,6}\) component. In that case the four cores in the
component have only three eligible neighbors.

For the converse, suppose a set of \(q\) cores has fewer
than \(q\) eligible neighbors. Every core still has at least
three distinct neighbors, so \(q\ge4\). Each layer-label
vertex has degree at most four, giving at most \(4(q-1)\)
incidences to eligible neighbors and at most twelve to
forbidden neighbors. Hence \(6q\le4(q-1)+12\), which forces
\(q=4\) and equality. All four cores must then meet the same
three forbidden and three eligible vertices. The six right
vertices already have degree four and the four cores have
degree six, so this is an isolated \(K_{4,6}\) component.

In particular, one can always reserve a color for a specified
outside vertex even with other outside vertices present.
Its three layer-label vertices each have at most three
ports and cannot be the forbidden triple in the exceptional
component. Color the covering matching first and five-color
the remaining bipartite incidence graph. This extends across
the specified outside vertex. Additional outside vertices
still have to be handled. The forbidden-triple criterion
was checked on 7,990 instances, including 200 failures
matching the exceptional case.

A larger targeted repair screen imposed one of the boundary
patterns requiring two individual replacements and an
isolated boundary whose three groups use all six colors.
On 11, 13, 15 and 19 cores it found 1,439 realizable initial
colorings. Of these, 1,432 could be repaired in two exchanges
and seven required three. None required four in this screen.

### The first reserved matching can obstruct the second

Fix two outside vertices with different reserved colors and
let \(F_0,F_1\) be their respective sets of forbidden
layer-label vertices. Choose a covering matching avoiding
\(F_0\). For a set \(Q\) of \(q\) cores let \(t_Q\) count
the original incidences from \(Q\) to \(F_1\), and let
\(k_Q\) count the edges of the first matching on those
incidences. Removing the first matching and forbidding
\(F_1\) leaves exactly \(5q-t_Q+k_Q\) eligible edges at
\(Q\). A Hall violation for the second matching therefore
requires
\[
q+4\le t_Q-k_Q\le9.
\]
There are at least two eligible neighbors at each core, so
only sets of sizes three, four and five need checking.
In particular, if the three, four and five largest core
values of \(t_i-\mathbf1_{M_0(i)\in F_1}\) sum to at most
six, seven and eight respectively, the second matching
exists. Here the bound for a size applies only if that many
cores exist. A randomized screen of 6,000 incidence graphs
found both matchings by the first sequential choice.

The first choice can nevertheless fail on an actual regular
completion. Use nine cores and two outside triples `000`
and `111` on the private labels. The following replacement
pairs give each private layer-label vertex total degree four.

| Layer | Replacement pairs in core order |
| --- | --- |
| First | 12, 12, 12, 04, 03, 34, 34, 04, 23 |
| Second | 12, 12, 12, 04, 34, 03, 02, 34, 34 |
| Third | 12, 13, 14, 23, 03, 02, 24, 34, 04 |

For the first reserved color, the matching
`32 33 34 24 23 13 22 14 12` avoids all private label-0
positions. After its removal the first three cores see
only first- and second-layer label 2 in the eligibility
graph for the second color. They cannot all be matched.

A different first matching allows both colors. The two
covering matchings, in the same notation and core order, are
`22 11 21 33 24 23 13 14 12` and
`32 12 34 14 10 20 22 24 13`. The incidences are
available, the matchings are disjoint, and the second avoids
private label 1 in every layer. The residual bipartite graph
takes the remaining four colors.

Equivalently, one can seek the union of the two matchings
as a factor of degree two on cores and degree at most two
on layer-label vertices. A vertex in both forbidden sets
must have degree zero, and one in just one forbidden set
can have degree at most one. A selected path with both
endpoints constrained must have its endpoints in different
forbidden sets: a path between right vertices has even
length, so the endpoint edges take opposite colors. Cycles
and paths with at most one constrained endpoint can be
oriented freely subject to that endpoint. This is an exact
joint test for a selected factor.

### Two specified outside vertices can always be reserved

For two distinct outside triples, one can choose two disjoint
covering matchings avoiding their respective forbidden sets
\(F_0,F_1\). To apply the preceding Hall bound, call a core
fully exposed if it meets all three vertices of \(F_1\).
Choose the first matching so that the adjusted exposures
\(t_i-\mathbf1_{M_0(i)\in F_1}\) satisfy the bound. Recall
that each forbidden vertex has degree at most three, and
a shared forbidden vertex has degree at most two.

**Disjoint forbidden sets.** Add dummy cores if needed to
bring each of the three vertices of \(F_1\) to degree three.
A dummy core uses the deficient vertex and five fresh
layer-label vertices. The constructed matchings can be
restricted back to the original graph. Let \(s\) be the number
of fully exposed cores, so \(s\le3\). We will match those
cores into \(F_1\) and saturate all of \(F_1\).

First match the other cores, forbidding both sets. The total
number of incidences at these cores removed by forbidding
the sets is at most \(18-3s\). For \(s=1\), a Hall deficiency
of three or more on \(q\) cores would require
\(6q-15\le4(q-3)\), impossible for \(q\ge3\). For \(s=2\),
a deficiency of two or more would require
\(6q-12\le4(q-2)\), hence \(q\le2\). Every non-fully-exposed
core has at least one remaining neighbor, so this is also
impossible. For \(s=3\) no other core meets \(F_1\) and the
single-color reservation lemma applies. For \(s=0\), a
deficiency of four or more would require \(6q-18\le4(q-4)\),
impossible for \(q\ge4\).

Now restore the vertices of \(F_1\). A covering matching
of the other cores exists by restricting a covering matching
that avoids \(F_0\) alone. Starting from a maximum matching
that also avoids \(F_1\), augment to cover the other cores.
At most \(3-s\) augmentations are needed, each using at most
one new vertex of \(F_1\). Assign the fully exposed cores
distinct unused vertices of \(F_1\). Keep those assignments.
Each remaining vertex of \(F_1\) has \(3-s\) neighbors among
the other cores, so those vertices can be covered by a
matching. Augment it to cover the other cores without
uncovering those vertices, using the existence of the
covering matching just constructed. This gives the desired
first matching. The adjusted exposures now sum to six
and satisfy all the bounds for the second matching.

**Overlapping forbidden sets.** An eligible edge into
\(F_1\setminus F_0\) can always be forced into the first
matching. After fixing that edge, delete its core and right
endpoint as well as \(F_0\). At most eleven incidences are
lost at the remaining cores. A Hall violation would require
\(6q-11\le4(q-1)\), hence \(q\le3\). Each remaining core
has at least two eligible neighbors, so only \(q=3\) is
possible. That would require all three cores to lose at
least four incidences each, exceeding eleven.

If two forbidden vertices are shared, the total exposure
is at most seven. With no fully exposed core, any first
matching works. Otherwise force an edge from a fully exposed
core to the sole unshared vertex. The adjusted total is at
most six.

If one vertex is shared, the total exposure is at most eight.
With zero fully exposed cores, force an edge on an unshared
vertex if the total is eight. With one fully exposed core,
force one of its edges onto an unshared vertex. The adjusted
total is at most seven, and no core has adjusted exposure
three. The case of two fully exposed cores allows both to be
matched to the two unshared vertices. To see that the two
fixed edges extend, delete those cores and right endpoints
and \(F_0\). At most eight incidences are lost on the remaining
cores: at most six at \(F_0\) and at most one at each of the
two unshared vertices. Every remaining core has at least
one eligible neighbor. A Hall violation would require
\(6q-8\le4(q-1)\), hence \(q\le2\). Two cores with only one
neighbor would lose at least ten incidences, which is
impossible. The adjusted total in this case is at most six.

These cases exhaust distinct triples. Applying the earlier
Hall bound to the second color completes the reservation.
In particular, this proves six-colorability for the port
model with exactly two outside vertices. A separate
matching implementation checked the sufficient exposure
bounds and the resulting disjoint matchings on 1,500
sampled cases, including concentrated exposures and all
three possible sizes of the forbidden-set intersection.

### The third matching can have an arbitrarily large smallest Hall obstruction

After two covering matchings have been removed, let \(t_Q\)
be the remaining number of incidences from a core set \(Q\)
to the forbidden positions for the third color. Its
eligible incidence count is \(4|Q|-t_Q\). In particular,
if there are at most three forbidden incidences in the
whole residual graph, Hall holds. With four forbidden
incidences there need not be a bound on the size of the
smallest deficient set.

Here is a regular family attaining that limit. Let \(q\ge4\)
be a multiple of four. Start with \(q\) cores called \(Q\).
Create a connected four-regular bipartite graph on
these cores and \(q\) temporary right vertices. In layer
one, the two cores in group \(j\) both meet right vertices
\(j,j+1\) modulo \(q/2\). In layers two and three, give each
group of four consecutive cores one common right vertex per
layer. Delete right vertex 0 of layer one. Its four former
cores come in two pairs. The resulting graph will be
exactly the eligible graph of \(Q\) for the third color.

Use two dedicated outside labels per layer, denoted 0
and 1 **only in the outside triples**, with triples
\(110,111,000,001\) in that order. Reserve the first two
colors for the first two triples. Replace the deleted
incidences in one pair of former cores by outside label
0 of layer one. In the other pair put the replacements
at outside label 0 of layer two. All four replacement
incidences are forbidden for the third color at triple
\(000\).

At each core of \(Q\) add the first two reserved incidences,
normally in layers two and three. For the pair whose
replacements were moved to layer two, move the usual
layer-two reserved incidence to layer one. Each layer now
has precisely two ports per core. In each pair of cores,
assign the two reserved colors in opposite order to the
two layers used. In each layer the two colors occur equally
often. Pair their occurrences and use a separate new
right label for each pair, so that each new label is used
once by each reserved matching.

There are now \(q/2+2,3q/4+1,3q/4+2\) right labels in the
three layers, including the dedicated outside labels. Make
each total \(q+3\) with fresh labels. There are \(q+4\) new
labels in total and we add that many filler cores. Group
these cores by layer, one core per fresh label of the
layer. In each group put two reserved incidences at each
core, using the corresponding fresh label for the first
color and the next fresh label cyclically for the second.
Every group has at least two labels. This covers all filler
cores without reusing a right vertex of either matching
on \(Q\).

In each layer, the remaining degree deficits sum to twice
the number of filler cores without a pair in that layer.
List the labels with multiplicity equal to their deficits.
Pair the first half of the sorted list with the second
half. Every deficit is at most four, and each half has at
least four entries, so no pair repeats a label. This
completes the four-regular incidence counts, including
the four outside triples.

After removing the two reserved matchings, the third
color is forbidden at the three outside label-0 positions.
The filler cores lose only the two forbidden incidences
in layer three, since the forbidden ports in the first
two layers are all in \(Q\). Thus the filler cores satisfy
Hall and have no eligible right vertex in common with
\(Q\). On \(Q\), deleting one right vertex of a connected
four-regular bipartite graph preserves Hall for every proper
core subset: before deletion, equality in Hall's degree
count would isolate that subset and its neighbors. The
whole set \(Q\) has only \(q-1\) eligible neighbors.
Hence the smallest deficient set has size exactly \(q\).

The degree counts and selected matchings were checked for
\(q=4,8,\ldots,104\), and the smallest deficient sizes were
checked by exhaustive subset enumeration through \(q=12\).
This obstruction concerns a fixed choice of the first two
matchings. It leaves open whether a better joint choice
can always reserve the third color.

Joint matching is feasible in every constructed instance tested,
\(q=4,8,\ldots,104\). The binary variables correspond to an
eligible core-to-label incidence and one of the three colors, with
eligibility determined by the corresponding outside triple. Require
exactly one selected incidence per core and color, at most one per
label and color, and at most one per incidence across colors. An
integer solver found a solution for each size, and the selected
incidences were checked directly against those constraints. This
finite check leaves the general joint matching question open.

A single reassignment suffices throughout this family. At either
core whose deleted layer-one edge was replaced by the layer-one
outside label 0, move its reserved color from layer two to that
replacement incidence. Both reserved colors allow the replacement,
since their outside triples start with 1. No reserved matching
used an outside label, so the new incidence creates no collision.
The port freed in layer two goes to a reserved label that had no
eligible third-color incidence in \(Q\), since both of its incidences
there were reserved. The replacement port itself was forbidden to
the third color. Thus proper subsets of \(Q\) keep their neighbors,
and \(Q\) gains the one it lacked. A third matching on \(Q\) can
use the newly freed port for this core and \(q-1\) old right vertices
for the rest. In the filler graph, exclude that newly freed label.
Every residual filler label has degree at most two. The fresh
labels each have two reserved incidences, the labels used by the
reserved colors in \(Q\) each have two incidences in \(Q\), and the
outside labels each have two outside occurrences. The old eligible
labels of \(Q\) have no filler incidences. The fillers lose at most
four incidences in total, two to the excluded label and two to the
third color's layer-three forbidden label. Therefore a filler set of
size \(s\ge2\) has at least \((4s-4)/2\ge s\) neighbors. A singleton
loses at most two incidences since its labels are distinct. Hall
gives a filler matching disjoint from the matching on \(Q\).
Direct checks verified this repair for \(q=4,8,\ldots,104\).

More generally, suppose the residual graph has maximum Hall
deficiency one and just one inclusion-minimal deficient core set
\(S\). Move a reserved color at one core of \(S\) to a label unused
by that color and forbidden to the third. If the freed label
lies outside the residual neighborhood of every deficient set,
this move repairs Hall. Every deficient set contains \(S\) and
gains the freed neighbor, while no set loses a neighbor.

### Testing a single reassignment with maximum matchings

For any two fixed covering matchings, the third matching has
deficiency at most two. The three forbidden labels each have
at most three core incidences, so deleting them removes at
most nine ports. A core subset of deficiency \(d\) must lose
at least \(4d\) ports by the degree count.

Let \(G\) be the current residual graph for the third color and
let \(d\) be its maximum Hall deficiency. Consider moving a reserved
color to an incidence forbidden to the third, at a label unused by
that reserved color. Assume its old incidence \(iv\) is eligible
for the third. The move adds just \(iv\) to \(G\). It improves the
size of a maximum third matching exactly when \(i\) belongs to every
set of deficiency \(d\) and \(v\) belongs to none of their
neighborhoods. Indeed a single added incidence lowers any set's
deficiency by at most one, and does so exactly when the set
contains \(i\) and its old neighborhood omits \(v\). The
maximum-witness criterion was checked on all 512 bipartite graphs
with three vertices on each side.

The criterion can also be evaluated for all such moves using one
maximum matching of \(G\). Direct unmatched edges from cores to
labels and matched edges from labels to cores. An improving move
has its core reachable from an unmatched core and its label able
to reach an unmatched label. An augmenting path in the new graph
must use the added edge. Conversely, concatenate the two existing
directed paths with that edge. The paths are disjoint, since a
shared vertex would yield an augmenting path in the old graph.
This gives a direct test even when the initial deficiency is two.

### A single reassignment always improves deficiency two

Suppose the two reserved triples and the third triple are distinct,
and the third graph has maximum deficiency two. Then a legal
single reassignment always reduces the deficiency to one.

Write \(F\) for the third triple's three labels. The maximizers
of \(|Q|-|N(Q)|\) are closed under union and intersection by
supermodularity. Let \(S\) and \(T\) be their intersection and
union. Both have deficiency two. In particular at least eight
residual ports from \(S\) meet \(F\), and each of the three
labels has at least two such ports from \(S\) because each has
degree at most three.

Let \(t\) count residual ports from \(T\) to \(F\). The
\(4|T|-t\) eligible incidences into \(N(T)\) leave at most
\(4(|T|-2)-(4|T|-t)=t-8\) degree slots there for reserved
incidences. At most \(9-t\) reserved incidences anywhere can
meet \(F\). Hence among all reserved incidences from \(T\),
at most one meets \(N(T)\cup F\). Also at most one reserved
incidence anywhere meets \(F\), since \(t\ge8\).

Each reserved color allows at least one label in \(F\) because
its triple differs from the third. Pick a reserved color whose
matching uses no label of \(F\), which exists by the preceding
bound, and one label \(v\) of \(F\) that it allows. At least
two distinct cores of \(S\) have a residual port to \(v\). For
at least one such core its reserved port of the chosen color
goes outside \(N(T)\cup F\). Move that color to its port at
\(v\). The freed port is eligible for the third color, its
core belongs to every maximum-deficiency set, and its label
belongs to none of their neighborhoods. The single-port criterion
then lowers the deficiency by one.

### Deficiency one can defeat moves onto third-forbidden labels

Take outside triples `000,122,112,222`, and reserve colors
\(A,B\) for `122,112` respectively. Use layers numbered 0, 1, 2.
In each of the following four cores include the label 3 in each
layer. Include the other three ports shown below, with each pair
giving the layer and label. The table gives all six ports of each
core.

| Core | Other residual port | Reserved \(A\) | Reserved \(B\) |
| --- | --- | --- | --- |
| 0 | (1,0) | (2,0) | (0,0) |
| 1 | (2,0) | (1,4) | (0,4) |
| 2 | (0,0) | (1,0) | (2,5) |
| 3 | (1,0) | (0,0) | (2,0) |

Extend to ten labels per layer and eighteen cores. Allocate the
fourteen filler cores to the layers in groups of five, five and
four. In each group put the two reserved ports in that layer,
using labels unused by the four displayed cores and the outside
triples. Match \(A\) to the labels in increasing order and \(B\)
to the cyclic shift by one. In each layer fill the remaining
degree slots by listing them in increasing label order, splitting
the list in half, and assigning corresponding entries of the
two halves to successive cores without ports in that layer.
The halves have sizes nine, nine and ten, exceeding any label
multiplicity. This gives distinct labels per core and layer.

For the third color at `000`, the four displayed cores see just
the three layer-label vertices with label 3. A move onto a third-forbidden label can improve this set only
by freeing an eligible reserved incidence at one of these cores. Color \(A\) already uses
all three forbidden labels. Color \(B\) uses the forbidden label
in layers 0 and 2, and both cores with a residual port at the
forbidden label in layer 1 already use a forbidden port for
\(B\). A move outside these four cores leaves their neighbor set
unchanged.

An unrestricted one-port move repairs the completed instance.
Move \(A\) at core 1 from (1,4) to (1,3). The third matching
can use the freed label at core 1, and its remaining cores still
see all three cross labels. A direct matching check gave size 17
before the move and size 18 afterward and confirmed that every
legal move onto a third-forbidden label leaves the matching short.

### Repair when the Hall count is tight

Suppose the third graph has maximum deficiency one. Let
\(S\) and \(T\) be the intersection and union of its deficient
sets. A single move at \(i\in S\) suffices if it frees an eligible
label \(v\notin N(T)\) and takes a residual port to a label
\(w\) which also has another neighbor in \(S\).

Every deficient set contains \(S\), so it gains \(v\) and keeps
\(w\). Only a tight set \(U\) with \(|N(U)|=|U|\) could become
deficient after losing \(w\). If it loses \(w\), it contains
\(i\) and misses the other neighbor of \(w\) in \(S\).
Thus \(S\cap U\) is a proper subset of the minimal deficient
set \(S\), and its deficiency is at most zero. Supermodularity
forces \(S\cup U\) to have deficiency one. Hence \(U\subseteq T\)
and it gains \(v\), offsetting the lost neighbor.

In particular, suppose \(T\) has exactly four residual ports
to the third triple's forbidden labels. Then \(S\) also has
exactly four, and degree counting shows that every label in
\(N(S)\) has four eligible incidences in \(S\). Likewise the
eligible incidences from \(T\) fill every slot at \(N(T)\).
If \(|S|\ge7\), some core in \(S\) has no residual forbidden
port and at least one eligible reserved port. Indeed at most
four cores have residual forbidden ports, and at most two cores
have both reserved ports forbidden, since at most five incidences
to the forbidden labels remain after accounting for the four
from \(S\). At the chosen core, the eligible reserved port goes
outside \(N(T)\). Its reserved color allows at least one of the
four distinct residual labels, since it forbids only three.
That target has three other neighbors in \(S\), so the move
satisfies the repair criterion.

### Bounding the remaining deficient sets

Write \(s\) and \(t\) for the residual port counts from \(S\)
and \(T\) to the third triple's forbidden set \(F\).
The degree slots at \(N(T)\) beyond the eligible incidences
from \(T\) number at most \(t-4\). At most \(9-t\)
additional incidences meet \(F\), so at most five reserved
incidences from \(T\) go to \(N(T)\cup F\). Call these
reserved incidences bad.

If a forbidden label has three residual incidences in \(S\),
its degree slots are full once the third outside occurrence
is counted. Neither reserved color forbids it or uses it.
Among the six reserved incidences at its three neighbors in
\(S\), at least one is good. Moving that color to the forbidden
label repairs the matching. Accordingly assume each forbidden
label has at most two residual incidences in \(S\), so
\(4\le s\le6\).

Every label in \(N(S)\) has at least two residual neighbors
in \(S\). If a label had just one neighbor \(i\), deleting
\(i\) from \(S\) would lose at least one label and preserve
deficiency, contradicting minimality. Thus a good reserved
incidence can move to any eligible residual target at its
core provided the target is allowed and unused by that color.
For each target that prevents the move, one of the
\(s-4\) available slots at \(N(S)\) is used by an outside
occurrence or an already reserved incidence of that color.
If a target prevents both colors from moving, it costs two
distinct slots, one for each color.

Let \(r\) count residual forbidden ports and \(b\) count bad
reserved ports at a core. If no move works, then
\[
(4-r)(2-b)\le s-4.
\]
The \(4-r\) eligible targets at the core are distinct, and
each must prevent every good color from moving. For
\(s\le6\), the inequality gives \(b=2\) when \(r\le1\)
and \(b\ge1\) when \(r=2\). Hence \(r+b\ge2\) at every
core and \(r+b\ge3\) at every exposed core. There are at least
\(\lceil s/3\rceil\) exposed cores, so
\(2|S|+\lceil s/3\rceil\le s+5\). This excludes five or
more cores. For \(s=4\), every core has \(b=2\), giving
\(|S|\le2\). For \(s=5\), cores with \(r\le2\) have
\(b=2\), and those with \(r=3\) have \(b\ge1\). Thus
\(\sum(r+b)\ge2|S|+s-\lfloor s/3\rfloor\), which
excludes four cores when \(s=5\).

Enumerating the residual bipartite graph on \(S\) and its
\(|S|-1\) eligible labels gives the following counts. Right
vertices remain numbered, and descriptions differing only
by permutation of cores are counted once. Each row is a
nonempty subset of the right vertices. For each sorted
multiset of rows, impose right degree at most four, compute
\(s=4|S|-|E|\), and test Hall on every proper core subset.
Apply the per-core inequality above and keep
a graph only if the resulting lower bounds on bad reserved
incidences sum to at most five. The checker reports residual
graphs and their layered descriptions before assigning the
two reserved colors.

| Cores | Residual graphs | Layered descriptions |
| --- | ---: | ---: |
| 2 | 1 | 3 |
| 3 | 1 | 6 |
| 4 | 0 | 0 |

All surviving descriptions have \(s=6\). For four cores,
each row has at most three eligible targets, so \(r\ge1\).
The only exposure distributions are \((3,1,1,1)\) and
\((2,2,1,1)\), both of which force at least six bad reserved
incidences. For two or three cores, the surviving graph is
respectively the complete bipartite graph with one or two
labels. In the three-core graph, any good color at a core
must be blocked at both eligible targets. Their two degree
slots can block only one color this way, so all good
incidences have the same color. The two endpoints for each
core's reserved ports remain to be assigned.

### Three specified outside vertices can always be reserved

Among all pairs of disjoint covering matchings for the first
two specified triples, minimize the third matching's deficiency.
Among the minimizing pairs, maximize the number of their
reserved incidences into the third triple's forbidden set \(F\).
Such pairs exist by the two-matching theorem. A deficiency of
two is impossible by the reassignment proved above.

Suppose the minimum is one. The one-port repairs and slot
bounds above leave only the two- and three-core cases, with
exactly two residual incidences at each label of \(F\) in
the minimal deficient set. At each of the three labels, the
two residual incidences and the third outside occurrence
leave at most one degree slot. There are therefore at most
three reserved incidences into \(F\) in the entire graph.
Also, at each label at least one of the first two colors
allows that label and has no incidence already reserved
there. Blocking a color requires either its distinct outside
occurrence or an already reserved incidence of that color,
and there is only one slot for both kinds of blockage.

For each label choose such an allowed and unused color.
At each of the two residual neighbors of the label in the
deficient set, that color's old reserved port must already
meet \(F\). Otherwise the color could move to the label:
this would free an eligible incidence for the third color
and delete none of its eligible incidences. The new pair
would either improve deficiency or keep it and increase
the number of reserved incidences into \(F\), contradicting
the choice of pair.

If both colors are chosen, they require at least two
reserved incidences each into \(F\), exceeding the total
of three. Thus the same color is chosen at all three labels.
It occupies at least two of the three spare slots by the
previous paragraph. At either of those occupied labels the
other color must be allowed and unused, since the one spare
slot is already taken by the first color. Applying the same
argument to that other color requires two further reserved
incidences into \(F\), again exceeding three. This rules
out deficiency one and proves the three-matching theorem.

### Reserved matchings can cover all degree-four labels

Given \(r\ge2\) disjoint covering matchings, each avoiding its
own forbidden label set, they can be adjusted so that every
degree-four private layer-label vertex occurs in a reserved
matching. Here \(r\le6\), and the forbidden sets consist of
labels used by outside triples. A degree-four label has all
four occurrences among the ports, so every reserved color
allows it.

To prove this, choose a legal collection of \(r\) matchings
minimizing the number of degree-four labels untouched by the
collection. Suppose \(x\) is such a label. From any reached
degree-four label \(y\), follow an unreserved incidence to a
core, and then follow any of that core's reserved incidences
to a label \(z\). If \(z\) is degree four and used by exactly
one reserved color, add it to the reachable set. Otherwise,
this step can terminate a repair. In that case take a simple
path of labels starting at \(x\) and ending with the terminating
step. In order along the path, move the reserved color at
each step's core from its old incidence at \(z\) to the
unreserved incidence at \(y\). Each destination has just
been vacated or was untouched initially. The original
unreserved incidences on the path remain available until
used, since their label endpoints are distinct. The path
covers \(x\), keeps every intermediate degree-four label
covered, and does not uncover a degree-four label at the
end. This contradicts minimality.

If there is no terminating step, let \(X\) be the reachable
labels and write \(m=|X|\). There are exactly \(m-1\)
reserved ports into \(X\), one at each label other than
\(x\), and \(3m+1\) unreserved ports. Each core has at
most \(6-r\le4\) unreserved ports. Every core with an
unreserved port to \(X\) has all of its \(r\) reserved ports
into \(X\), by the absence of a terminating step.
There are therefore at most \((m-1)/r\) such cores, which
account for at most \((6-r)(m-1)/r\le2(m-1)\) unreserved
ports to \(X\). This contradicts the count \(3m+1\).

In particular, after choosing three reserved matchings,
we can leave a residual graph of maximum degree three on
both sides. The residual graph has a proper three-edge-coloring.
If a fourth outside triple now forbids three labels to one
of those remaining colors, a fourth covering matching is
still an additional constraint. For a core subset with
\(u\) residual ports at its forbidden labels, its eligible
edge count is \(3|Q|-u\), so its Hall deficiency is at most
\(\lfloor u/3\rfloor\). The maximum shortfall after balancing
is therefore at most three cores.

### The fourth color can be brought within one core

Let \(F\) be the fourth specified triple's three labels. Start
with three reserved matchings balanced as above. We can
adjust them further to leave at most five residual ports
at \(F\), while keeping the residual maximum degree three.
The fourth matching then has deficiency at most one.

First reduce every label in \(F\) to residual degree at most
two. If a label has residual degree three, it has no
reserved incidence. The only outside triple using it is the
fourth, so all three reserved colors allow it. Start the
alternating-path search there. In this search a destination
at the far end of a reserved incidence is protected if
removing that incidence would raise a degree-four label
above residual degree three, or raise a label of \(F\)
already at or below residual degree two above that bound.
The protected labels are degree-four labels with one
reserved incidence and degree-three labels of \(F\) with
one reserved incidence. Both types allow all three colors.
Thus a protected label can be vacated and reoccupied by
the next step of the path.

If a search reaches no unprotected endpoint, its reached
set of \(m\) labels has \(m-1\) reserved ports and at least
\(2(m-1)+3\) residual ports. Every core with one of those
residual ports has all three reserved ports in the set. It
can contribute at most three residual ports, so the set
could have at most \(m-1\) residual ports, a contradiction.
Execute the path to the unprotected endpoint. The starting
label loses one residual incidence, and every previously
enforced bound survives. Repeating leaves at most six
residual ports to \(F\).

If six remain, choose one of the three labels as the start
again, with the same protection rule for the other labels.
The start has residual degree two. If it has degree three
in the original port graph it has one reserved incidence
and no other outside occurrence. If it has original degree
two it has no reserved incidence and at most one outside
occurrence besides the fourth. In either case at least two
reserved colors can occupy the start without a collision.
Use only these colors for the first step, and do not use
the start as the endpoint to be vacated. Later reached
labels are protected and allow all three colors after
vacating their unique reserved incidence.

Suppose this search has no valid endpoint. There are at most
\(m\) reserved ports into its reached set of \(m\) labels.
The \(m-1\) reached protected labels account for at least
\(2(m-1)\) residual ports. Every core incident to one of
these ports must have all three reserved ports into the
reached set, so \(3\lceil 2(m-1)/3\rceil\le m\). This is
impossible for \(m\ge2\). If \(m=1\), already at the first
step a neighbor of the start offers two candidate reserved
ports, and at most one goes to the start itself. Thus there
is a valid endpoint in this case as well. Executing the
path leaves five residual ports at \(F\) and preserves
the maximum degree bound.

### The last forbidden-port configuration

Retain the balanced three matchings and the upper bound of
two residual incidences per label of \(F\). Write \(t\) for
the total residual incidences at \(F\). If \(t\ge4\), start
an alternating-path search at every label of \(F\) with a
residual incidence. At a start only use colors that allow
the label and are unused there. For a label of residual
degree \(k\), at least \(k\) colors satisfy this condition:
besides the fourth outside occurrence and its \(k\) residual
ports, each remaining degree slot can block at most one
color. Allow the search to pass through only degree-four
labels with a unique reserved incidence. An endpoint outside
\(F\) that can spare its reserved incidence terminates the
repair. Such a path decreases \(t\) by one and maintains the
balance and the bounds on each label of \(F\).

Suppose none of these searches succeeds. If \(m\) protected
degree-four labels are reached, their \(3m\) residual ports
meet at least \(m\) distinct cores. All three reserved ports
of each such core must go to \(F\) or one of the reached
labels. Those labels together receive at most \(m+9-t\)
reserved ports. Hence \(3m\le m+9-t\), giving \(m\le2\).
If \(m>0\), even one reached label has three distinct
residual neighbors, requiring nine reserved ports where
there are at most \(m+9-t\le7\). Therefore \(m=0\).
At each residual neighbor of a label of \(F\), every color
available at that label must already use a port into \(F\)
at that core.

If two labels of \(F\) each have residual degree two, each
of their neighbors requires two distinct reserved ports
into \(F\). There are at most five reserved ports into \(F\)
in all, so their two neighbor sets must coincide. But a
core in both sets already has two residual incidences into
\(F\), leaving only one possible reserved incidence there.
This is a contradiction. It follows that we can always
reach \(t\le4\), and the only way to stop at four is a
distribution \((2,1,1)\).

Call the degree-two residual label \(x\), and the other
two \(y,z\). The two residual neighbors \(u,v\) of \(x\)
must each reserve a port at both \(y,z\). The residual
neighbors of \(y,z\) lie outside \(\{u,v\}\) and must each
reserve a port into \(F\). At most one further reserved
port into \(F\) is available, so both residual neighbors
are the same core \(w\), which reserves a port at \(x\).
All three labels have original degree three and exactly
one outside occurrence. The two colors free at \(x\) are
the two colors used at \(y,z\), with their assignments
exchanged between \(u\) and \(v\). The remaining color is
the one reserved at \(x\) by \(w\).

### Four reserved matchings suffice for the residual degree bound

For \(r=3,4,5\), suppose we have \(r\) disjoint covering
matchings with the prescribed outside restrictions. Then we
can leave a residual graph of maximum degree \(D=6-r\).
In particular, once four specified outside colors can be
reserved, balancing the remaining ports for two further
colors is automatic. This statement also holds on the
right side for \(r=4\) if the fourth matching misses just
one core.

Choose matchings minimizing the sum of residual-degree
excesses above \(D\) on the right, and start a search at a
label with residual degree above \(D\). The search follows
a residual port to a core and then an eligible reserved
port of that core to a label. At the start, consider only
colors allowed there and not already used there. At later
labels, consider the colors available after vacating the
reserved port by which the label was first reached. An
endpoint with residual degree below \(D\) absorbs one
extra residual port. If no such endpoint is reached,
add right labels to the search only on their first visit.
Each newly reached label has residual degree at least
\(D\), and the reserved port that would vacate it is
recorded. Along a successful search path, make the moves
in order from the start. Every intermediate label has an
unchanged residual degree at the end, while the initial
excess decreases. Distinct label endpoints ensure the
recorded reserved incidences are still present at their
respective steps.

At every search vertex at least three reserved colors are
available. Indeed a label has at most four occurrences
in all. At the start at least \(D+1\) are residual, and at
an intermediate label at least \(D+1\) would be residual
after vacating the recorded port. The other at most
\(3-D\) occurrences can block at most that many colors,
through either outside restrictions or incidences still
reserved. This leaves at least \(r-(3-D)=3\) colors.

If there is no endpoint, the \(m\) reached labels have
at least \(Dm+1\) residual ports and at most
\((4-D)m-1\) reserved ports. For covering matchings they
meet at least \(m+1\) distinct cores by residual degree
\(D\) on the left. Each such core offers at least three
reserved ports in the search, all of which must end at
reached labels. The resulting lower bound \(3(m+1)\)
exceeds \((4-D)m-1\). For four matchings with one missing
incidence, the reached labels meet at least \(m\) cores
because at most one core has residual degree \(D+1\).
Only that core can offer two ports instead of three.
The resulting lower bound \(3m-1\) still exceeds
\((4-D)m-1=2m-1\). Both cases contradict failure of
the search.

Consequently, in a regular core construction with exactly
four outside triples, assigning those triples distinct
colors always gives a proper six-coloring of all but at
most one vertex. Use the first three covering matchings
and the partial fourth matching proved above, then apply
the balancing argument. If a core lacks the fourth color,
discard one of its three residual ports, corresponding to
one original vertex. The remaining residual graph has
maximum degree two and can use the two unreserved colors.

### The three-forbidden-port search stays local

The same alternating-path search applies when \(t=3\).
If it has no endpoint, then it reaches no protected
degree-four labels. To see this, write \(m\) for their
number. They have \(3m\) residual ports, and the total
number of reserved ports into them and \(F\) is at most
\(m+6\). As before, \(3m\le m+6\) gives \(m\le3\).
A single reached label has three distinct residual
neighbors, each with all three reserved ports in the set
of reached labels or \(F\). If any label is reached, this
requires \(9\le m+6\), hence \(m=3\) with equality.

In that equality case all nine available reserved ports
are at the same three cores. Every reached label therefore
has these same three cores as its residual neighbors.
Those three cores use all their residual ports at the
reached labels, so none can also have a residual port
into \(F\). A start at a label of \(F\) still has some
available color at a residual neighbor. Its reserved
port for that color would have to be one of the nine,
but belongs to a different core. This contradiction
proves \(m=0\).

Thus for \(t=3\), as well as for \(t=4\), failure of the
path search is determined by the residual neighbors of
the three forbidden labels and their reserved ports into
\(F\), together with which colors are allowed and unused
at each label. For \(t=3\) the residual distribution is
either \((2,1,0)\) or \((1,1,1)\). In the first case,
both neighbors of the degree-two residual label reserve
the same two colors at the other two labels, in opposite
orders. The third color is blocked at the starting label.
The degree-one residual label has those two colors reserved
and no additional outside occurrence, so its unique residual
neighbor, a different core, must reserve the third color at
one of the two remaining labels. In the \((1,1,1)\) case
the residual incidences must meet at least two cores. If
they were all at one core, no reserved port there could
meet \(F\), and the first step of a search would succeed.

There is also a Hall constraint independent of the path
search. With \(t=3\), any deficient set contains all three
forbidden incidences and each label in its eligible
neighborhood has three residual neighbors in the set.
In the graph after deleting \(F\), no residual edge leaves
the induced bipartite graph on such a set and its
neighborhood. A minimal deficient set therefore gives a
connected component, since a component of a disconnected
deficient set would already be deficient.

### Two-color exchanges that break the terminal patterns

In the terminal four-port pattern, use the labels and cores
\(x,y,z,u,v,w\) above. Write \(A,B\) for the two colors
reserved at \(y,z\) and \(C\) for the color reserved at \(x\).
In the union of the \(A\) and \(C\) reserved matchings, the
component beginning at \(x\) is an alternating path. Its
other endpoint is a label incident only to \(A\) in that
union, since every core has one incident port of each color.
The path can exchange colors if its other endpoint allows
\(C\), since \(x\) allows \(A\) and each internal label
already allows both colors. The identical test applies to
the \(B,C\) union.

Any such legal exchange unlocks the forbidden-port search.
Indeed \(y,z\) are both endpoints in the two-color union,
and the path from \(x\) can contain at most one of them.
If the path contains \(u\) or \(v\), it contains that core's
port of the exchanged color at \(y\) or \(z\). Thus at
least one of \(u,v\) is untouched. Its \(C\) port lies
outside \(F\), while \(C\) is now free at \(x\). The
search can start at \(x\) and follow that port. It either
terminates immediately or reaches a protected degree-four
label. A failed search at \(t=4\) reaches no protected
degree-four labels, so the search succeeds. The number of
residual forbidden ports drops to three. Consequently,
failure of both two-color exchanges requires both of their
other endpoints to be labels forbidden to \(C\).

There is a related exchange in the three-port \((2,1,0)\)
pattern when the degree-two residual label \(x\) blocks
\(C\) by an outside occurrence. Let \(y\) be the
degree-one residual label, and use the same names
\(A,B\) for the colors reserved there. In the \(A,C\)
union start at \(y\), which has only the \(A\) port.
Its first core uses \(C\) outside \(F\). The other
endpoint of the path has only a \(C\) port. If this
endpoint allows \(A\), exchange the colors. The first
core now has \(A\) outside \(F\), and \(A\) is still
free at \(x\), which had neither color in the union.
The forbidden-port search from \(x\) succeeds by the
three-port localization result. This reduces \(t\) to
two and guarantees the fourth matching. The \(B,C\)
union gives the same test with the other neighbor of
\(y\). Thus failure of both tests in this subcase
requires an endpoint forbidden to \(A\) and one
forbidden to \(B\), respectively.

### Coloring the omitted port when the fourth triple has many shared labels

In the four-outside-triple construction, suppose one outside
triple shares at least four coordinate occurrences with the
other three triples, counting each matching coordinate
separately. Then a proper six-coloring exists with all four
outside colors distinct. Choose that triple as the fourth,
and call its color \(\alpha\) and its forbidden labels \(F\).
There are at most five core ports incident to \(F\), since
the fourth triple uses three of the twelve degree slots
there and the other outside triples use at least four.

Obtain the three balanced reserved matchings and run the
forbidden-port search until it stops or the fourth matching
is complete. If the fourth matching still misses a core,
the terminal descriptions for \(t=3,4\) show that no core
has three residual ports into \(F\). Choose an eligible
residual port \(uv\) at the unmatched core \(u\) of a maximum
fourth matching. Keep that port fixed during partial
balancing. The balancing proof still works: do not use
\(uv\) in the search, which leaves at least \(2m\) searchable
residual incidences for \(m\) reached labels. They still
meet at least \(m\) cores because only one core has residual
degree three. Those cores offer at least \(3m-1\) reserved
ports, exceeding \(2m-1\). After balancing, color the
residual graph with the two free colors after leaving
\(uv\) uncolored.

If \(\alpha\) is unused at \(v\), color \(uv\) with it.
Otherwise, there are at least three other colors \(\beta\)
both allowed and unused at \(v\): at most three colors
are occupied or forbidden because one of the four degree
slots at \(v\) is the uncolored port. For each such
\(\beta\), the \(\alpha,\beta\) components at \(u\) and
\(v\) are distinct alternating paths. The path beginning
at \(u\) starts with \(\beta\), and the one beginning
at \(v\) starts with \(\alpha\). If they formed one
path it would have even length and its endpoints would
be on the same side of the bipartition.

A legal exchange on either path supplies a common color
for \(uv\). The start of each exchange is legal by the
choice of \(\beta\) and \(v\). The far endpoint on the
core side would also be legal. On the label side, the
far endpoint of either path has a \(\beta\) port and
would acquire \(\alpha\). Thus if both exchanges fail
there must be two distinct labels of \(F\) each with
a port colored \(\beta\). Applying this to at least
three distinct choices of \(\beta\) requires at least
six colored ports at \(F\), contradicting the bound
of five. This colors the omitted port.

### A common coordinate also gives a full six-coloring

If the four outside triples all share one coordinate, the
corresponding label has no core ports. Use any of the four
as the fourth specified triple. Its forbidden set \(F\)
then contains this empty label. The balanced path search
cannot stop at four ports, since the terminal distribution
\((2,1,1)\) uses every label. It cannot stop at three ports
either. The only possible distribution with an empty label
is \((2,1,0)\), and the terminal description for that
distribution requires the label in the zero position to
carry two reserved ports. Consequently the path search
reaches at most two forbidden ports. Hall yields the fourth
matching and balancing gives the six-coloring.

More generally, if \(F\) has only six core ports in all,
the search cannot stop at a terminal \((2,1,0)\) pattern.
Such a pattern requires two residual ports at one label,
one residual plus two reserved ports at another, and two
reserved ports at the third. The four-port terminal pattern
likewise requires nine core ports into \(F\). The only
remaining local search failure when there are six core
ports is the three-port \((1,1,1)\) pattern.

The omitted-port argument also gives a test for a balanced
partial coloring in the six-port case. If the omitted
port is eligible for \(\alpha\), failure of all the
two-color repairs forces exactly three colors to appear
on the six ports into \(F\), each appearing twice at
different labels. In particular, if the number of those
ports colored with either of the two unreserved colors
is odd in aggregate, the omitted port can be repaired.

### The six-port case also has a full six-coloring

Suppose the fourth triple's forbidden set \(F\) has exactly
six core ports in all. After the path reductions, the only
possible failure has one residual port at each label of
\(F\) and a fourth matching missing one core. We can
partially balance the four matchings while keeping those
three residual degrees equal to one. We also keep one
eligible port at the unmatched core unreserved, to use
as the omitted port. Such a port exists because a terminal
three-port configuration meets at least two cores.

Modify the balancing search so it ignores the omitted
port and treats every label of \(F\) as protected. A reached
label of \(F\) must be vacated and reoccupied, so its
residual degree stays one. After vacating the recorded
incidence there, at least two of the four reserved colors
are available, since its two residual ports leave at most
two slots for blocking incidences or outside occurrences.
At all other labels the previous bound of three available
colors applies. The unmatched core may lack one of those
choices, and all other cores have every reserved color.

If a search fails, let \(m\) be the number of reached labels
outside \(F\), including the start, and \(f\) the number
inside \(F\). The labels outside \(F\) account for at
least \(2m\) searchable residual ports, even after ignoring
the omitted port. Each core has at most two searchable
residual ports. Write \(A\) for the cores meeting these
ports, so \(|A|\ge m\). The start alone has at least two
distinct searchable neighbors. The reached labels outside
\(F\) have at most \(2m-1\) reserved ports, and the reached
labels in \(F\) have at most three in total. Every offered
reserved port must go to one of the reached labels.

If \(|A|\ge m+1\), those cores offer at least \(3m+2\)
reserved ports into a set with at most \(2m+2\), which
is impossible. Otherwise \(|A|=m\ge2\), and all cores in
\(A\) have both searchable residual ports outside \(F\).
If \(f=0\), their at least \(3m-1\) reserved ports already
exceed \(2m-1\). If \(f>0\), at least one core outside
\(A\) is reached through the residual port of a label of
\(F\). Counting that core gives at least \(3m+1\) offered
reserved ports, allowing for the single missing color
across the entire set of cores. This again exceeds
\(2m+2\). Thus a balancing path always exists.

After balancing, color the two-color residual graph with
the omitted port removed. The three residual ports into
\(F\) are all colored with the two free colors because the
omitted port lies outside \(F\). The total of three is odd.
The omitted-port argument therefore yields a legal
two-color exchange and completes the six-coloring.

Together with the higher-overlap bound, this proves a
full six-coloring when some outside triple shares at
least three coordinate occurrences with the other three.

### A color-preserving balance test for seven forbidden ports

Suppose \(F\) has seven core ports in all and the
forbidden-port search stops with distribution \((1,1,1)\).
Each of the three reserved colors must occur at \(F\).
Otherwise a missing color allows at least one of the
three labels, since its outside triple is distinct from
the fourth. At the label's residual neighbor the color
has a reserved port outside \(F\), contradicting that the
stopped search reaches no such port. There are four
reserved ports at \(F\), so their color counts are
\((2,1,1)\). If partial balancing preserves those counts
and the three residual degrees, the omitted-port argument
completes the coloring. The two free colors fill only
three ports at \(F\), so at most one free color appears
twice there. At most two colors in total can then serve
as double blockers.

For the balance search, measure the residual degree after
excluding the omitted eligible port. It stays uncolored
and is not followed in the search. Use bound two at labels
outside \(F\), and protect the residual degree and reserved
colors at each label of \(F\). The earlier path procedure
works with these bounds. At a reached label outside \(F\)
at least three reserved colors are available, even if the
omitted port meets that label, since it consumes a degree
slot without blocking a color.

If a search fails, let \(m\) count the reached labels
outside \(F\). They have at least \(2m+1\) searchable
residual ports because the start is overloaded in that
degree count. Each core has at most two searchable residual
ports, so these labels meet at least \(m+1\) cores. Since
the start itself has at least three distinct neighbors,
there are at least \(\max(m+1,3)\) such cores. Every one
offers at least three reserved ports, except for the one
core missing a reserved color, which may offer two. The
reached labels outside \(F\) have at most \(2m-1\)
reserved ports, and the reached labels in \(F\) have at
most four. For \(m\ge2\) the demand \(3m+2\) exceeds
\(2m+3\), and for \(m=1\) the three neighbors offer at
least eight ports into at most five slots. Hence balancing
always succeeds with the required color counts.

### The seven-port case has a full six-coloring

A terminal \((2,1,0)\) pattern requires at least eight core
ports into \(F\). The two residual neighbors of the first
label reserve four ports into the other two labels. The
residual neighbor of the second label is a third core and
must reserve an additional port into \(F\). Together with
the three residual ports, this accounts for at least eight.
The terminal \((2,1,1)\) pattern at four residual ports
requires nine. Thus neither can stop the search when the
fourth triple has seven core ports at its forbidden labels.

Consequently, a core construction with exactly four outside
triples is six-colorable with all four outside colors
distinct whenever some outside triple shares at least two
coordinate occurrences with the other three. Only eight
and nine core ports at the fourth triple still need analysis
when the fourth triple is chosen to maximize overlap.

### Balance preserves the forbidden ports in every terminal pattern

The bound two on searchable residual degree outside \(F\)
can be reached while preserving each reserved color and
residual degree at \(F\) in any terminal three- or four-port
pattern. As above, exclude the omitted eligible port from
the degree count and protect every label of \(F\): it can
be vacated and refilled only with its original color.

Suppose a search fails. Let \(m\) be the number of reached
labels outside \(F\), \(E\) their searchable residual port
count, and \(n\) the number of cores incident to these
ports. Then \(E\ge2m+1\) and \(n\ge\max(m+1,3)\).
Those cores offer at least \(3n-1\) reserved ports.
There are at most \(2m-1\) reserved ports at the reached
labels outside \(F\), and at most six at \(F\). The
capacity bound immediately excludes \(m=1\) and \(m\ge4\).

There is a stronger incidence bound when \(m=2,3\).
Among the \(mn\) possible core-label pairs between these
cores and the reached labels outside \(F\), \(E\) are
occupied by residual incidences. The reserved ports
offered by these cores can therefore include at most
\(mn-E\) ports outside \(F\). At least
\((3-m)n+E-1\) of their offered ports must end in \(F\).
For \(m=2\) this number is at least seven, a contradiction.

For \(m=3\) it is at least six. Equality is necessary:
all six reserved ports at \(F\) are offered, and the
total capacity bound forces \(n=4\) and exactly eleven
offered ports. This is possible only with three residual
ports in \(F\) and original degree three at each label
there. As each label has at most two residual ports,
each has a reserved port, so all three are reached.
The four cores already meet at least seven searchable
residual ports outside \(F\). They cannot meet all three
remaining ports at \(F\), since each has at most two
searchable residual ports. The new core reached from
\(F\) supplies another offered port under the color
protection rule. It has every reserved color, since the
single missing color was already counted among the
four cores. This contradicts the total capacity.
Thus balancing succeeds.

### Two-color path tests after the final balance

After balancing, omit the chosen eligible port and use
the two free colors on the residual graph. The tests
below apply when at most one residual edge is colored
at the omitted port’s right label \(v\). If a free color appears at most once at \(F\) and is unused
at \(v\), the omitted-port exchange succeeds, since
failure for that color requires two blockers at \(F\).
This gives the following tests, using that paths between
right endpoints have even length and opposite edge
colors at their ends.

- In distribution \((2,1,0)\), the degree-two label uses
  both free colors. Color the edge at the degree-one
  label and the edge at \(v\), if any, alike. This makes
  the other color available and used only once at \(F\).
  The choice is possible unless those two labels are
  endpoints of the same path.
- In distribution \((1,1,1)\), choose a color for the
  edge at \(v\), if present, and for at least two of
  the three edges at \(F\). The other color is then
  available at \(v\) and used at most once at \(F\).
  This choice is possible unless there is a path from
  \(v\) to one forbidden label and another path between
  the other two forbidden labels.
- In distribution \((2,1,1)\), give the two singleton
  edges at \(F\) and the edge at \(v\), if any, the same
  color. The other color is available at \(v\) and
  occurs only at the degree-two label of \(F\).
  This choice is possible unless two of the specified
  right labels are endpoints of the same path.

### Recoloring the fourth outside triple with a free color

The unused-color repair can also start away from the
omitted port. Suppose an unreserved color \(\gamma\)
occurs at most once among the colored core ports at
\(F\). If it is absent, give the fourth outside triple
color \(\gamma\). Its previous color \(\alpha\) is now
unrestricted on the core graph. The omitted eligible
port can be colored directly with \(\alpha\) if the right
label has no such port. Otherwise choose any color allowed
and absent at that label. Exchange it with \(\alpha\) on
the alternating path starting at the omitted port's core.
The right endpoint, if there is one, acquires \(\alpha\)
and now allows it. The path avoids the omitted port's
right label by the same parity argument as before, so
the exchanged color can fill the omitted port.

If \(\gamma\) occurs once into \(F\), at label \(x\), choose
a color \(\beta\ne\alpha\) allowed and unused at \(x\).
There are at least two choices because there are six
colors and at most four incident colors or outside
restrictions at \(x\), including \(\alpha\) and
\(\gamma\). The \(\gamma,\beta\) component from \(x\)
is an alternating path. Exchanging it is legal at \(x\)
and at its far endpoint, which, if on the right, would
acquire the unreserved color \(\gamma\). If that
endpoint is outside \(F\) or is a core, the exchange
removes the sole occurrence of \(\gamma\) into \(F\).
Neither of the exchanged colors is \(\alpha\), so the
same omitted core still lacks \(\alpha\). The preceding
outside recoloring then completes the six-coloring,
even if both free colors were used at the omitted
port's right label before the repair.

If all such exchanges fail to remove \(\gamma\) from
\(F\), every candidate path must end at one of the
other two labels of \(F\), at a port of its candidate
color. These are additional endpoint conditions beyond
the free-color path pairing tests. With exactly three
residual ports at \(F\), at least one free color always
occurs at most once there, so this test always applies.

### The double-blocking colors restrict the remaining cases

Call a color a double blocker if it occurs at least twice
at \(F\) on colored core ports. If the omitted-port
exchanges all fail, every color available at the omitted
right label \(v\) is a double blocker. At least three
colors are available. In particular, if only two reserved
colors can be double blockers and exactly one free color
can be a double blocker, then that free color must be
available at \(v\). Consequently at most one free-colored
edge is present there, and if there is one it uses the
other free color. This also handles states with two
free-colored edges at \(v\), since neither free color
would then be available.

For eight core ports at \(F\) and three residual ports,
the five reserved ports there have multiplicities
\((3,1,1)\) or \((2,2,1)\). For the terminal
\((1,1,1)\) degree distribution, every reserved color
must appear by the earlier argument. For the terminal
\((2,1,0)\) degree distribution, the two colors at the
last two labels have two reserved ports each, and the
third color has at least one. After the color-preserving
balance, at most one free color is a double blocker.
The \((3,1,1)\) multiplicities therefore guarantee a repair.
With \((2,2,1)\) the only failure can be a boundary-path
pairing described above. More precisely, the omitted
label must carry the singleton free color, since if it
carried no free color the singleton color would be
available for a repair.

For nine core ports and three residual ports, if the
six reserved multiplicities are \((3,2,1)\), the same
boundary-path restriction applies. The other possible
multiplicities in the terminal \((1,1,1)\) case are
\((2,2,2)\), since each reserved color occurs at least
once and at most three times. In the terminal
\((2,1,0)\) case the two doubly reserved colors at
the last two labels cannot occur at the first,
which already has both as available colors. The
remaining color then occupies the third slot at the
fully reserved label and the one reserved slot at the
degree-two residual label. This gives \((2,2,2)\).

For the terminal four-residual-port pattern, the
reserved multiplicities are \((2,2,1)\). If the two
singleton labels can be given the same free color,
the free multiplicities become \((3,1)\). Failure
then again requires the singleton free color at the
omitted label, which forces the path-pairing obstruction.
If the two singleton labels are endpoints of one path,
their opposite colors instead give free multiplicities
\((2,2)\), and the double-blocker count alone does
not decide the repair.

### Moving the omitted port before a two-color exchange

Fix the colors off the core containing the omitted port.
Each of its six port labels has at least three locally
available colors after those fixed incidences and the
outside restrictions are counted. The assignments on the
core are therefore a six-by-six bipartite matching problem
between ports and colors. Starting with a five-port
assignment, we can rotate the omission by moving an
available color onto the omitted port and vacating that
color's former port at the same core. If the sixth color
cannot be inserted by such rotations, alternating
reachability from the omission gives at least four
different attainable omitted positions. Indeed the
reachable positions have at least three available colors
between them, and each such color must already be matched
to another reachable position. Since a specified outside
color forbids at most three labels, at least one of the
attainable omitted positions allows the missing color.

A concrete example also shows why the omission should
sometimes move even before attempting a two-color repair.
Use the second six-core example in the reserved-color
section, with the same port order and outside colors
`1230`. The proper partial coloring is
`-30524 | 513042 | 512340 | 245310 | 431205 | 102453`.
The omitted port is (layer 0, label 6) at core 0, and
its missing core color 1 is forbidden at that label.
The available colors there are 0, 2 and 4. The alternating
paths from core 0 against color 1 end at labels
(layer 1, label 6), (layer 2, label 6) and
(layer 2, label 6), respectively. All three endpoints
forbid color 1, so none of those exchanges fills the
original omission.

Move color 0 from (layer 1, label 6) at core 0 to the
omitted port. The new omission can use color 5 after
changing (layer 1, label 7) at core 0 from 5 to 1.
The latter is a one-edge alternating exchange. Direct
checking of all port and outside conflicts verifies the
resulting coloring
`035124 | 513042 | 512340 | 245310 | 431205 | 102453`.
This witness concerns an omitted port that initially
forbids its missing core color.

### Counting blockers over all omitted positions

Fix the colors outside the omitted core \(u\) of a
partial coloring, and let \(\alpha\) be its missing color,
assigned to one specified outside triple. Let \(F\) be the
forbidden labels for that color. Consider every position
that the omission can reach by rotations within \(u\),
without changing its missing color. Suppose \(k\) of these
positions are eligible for \(\alpha\). If none of these
positions admits a completion by a two-color exchange,
there are at least \(3k\) colored core ports at \(F\) that
are not incident to \(u\).

For each eligible position, put the omission there and
write \(v\) for its label. If \(v\) has no \(\alpha\)
port, the omission can be filled immediately. Otherwise
at least three other colors are allowed and unused at
\(v\). For each such color \(\beta\), the blocking
\(\alpha,\beta\) path from \(v\) ends at a label in \(F\)
with a \(\beta\) port. This path does not use \(u\):
it would have to end there with color \(\beta\), making
an even path from a right vertex to a core. Thus the
blocking path depends only on the fixed coloring
outside \(u\). For any fixed \(\beta\), distinct eligible
omitted positions have distinct \(\alpha\)-only right
endpoints in that fixed two-color graph. Two such
endpoints cannot belong to one path, since the edge
colors at right endpoints of a path are opposite.
Their blocking \(\beta\) ports at \(F\) are therefore
distinct. Ports for different \(\beta\) are distinct
as well, proving the bound.

At least four omitted positions are attainable unless
the core can be completed directly. A core with at most
one port into \(F\) therefore has at least three eligible
positions. If it has one port into \(F\), at most eight
core ports there lie outside \(u\), contradicting the
bound of nine blockers. If it has none, there are at
least four eligible positions and at most nine ports
outside \(u\), contradicting the bound of twelve.

Apply this to a minimal deficient set \(S\) of the
fourth-color residual graph. We can choose any core
of \(S\) to be the one the fourth matching misses.
Indeed the maximum matching covers all other cores
and uses all of \(N(S)\) within \(S\). Every proper
subset of \(S\) satisfies Hall, so replace its internal
matching with one on \(S\) minus the chosen core,
keeping the rest fixed. If a core of \(S\) has at most
one original port into \(F\), choose it, partially
balance and use the preceding repair. Thus the
four-outside-triple six-coloring is proved unless
the minimal deficient set has two to four cores and
each has at least two original ports into \(F\).
The upper bound follows from the total of at most
nine original ports into \(F\). The lower bound
holds in the terminal patterns because no single
core has all three residual ports into \(F\).

### The remaining deficient sets have five residual forms

Apply the omitted-position bound whenever a core in the
minimal deficient set \(S\) has at most one original port
into \(F\). Otherwise every core of \(S\) has at least two
such ports. As above, a terminal search has three or four
residual forbidden ports. If \(s\) of them meet \(S\), then
\(s\ge3\), since the eligible count is \(3|S|-s\) and
each label has residual degree at most three.

A two-core set cannot occur. Its eligible neighborhood
would be one label, allowing at most two eligible ports,
one at each core. Therefore \(s=4\), with two forbidden
residual ports at each of the two cores. The terminal
four-port pattern has only one core with two such ports.

For the terminal four-port pattern \((2,1,1)\), its
three specified cores use all nine original ports at
\(F\), three at each core. The set \(S\) therefore cannot
contain other cores. As \(|S|\ge3\), it consists of
exactly those three. The two cores with one forbidden
residual port each see both eligible labels, and the
third sees just one. In particular its two eligible
labels lie in distinct layers: each of the first two
cores already has one port into \(F\) in each layer and
so has only one eligible slot per layer.

For the three-port pattern \((2,1,0)\), the two residual
neighbors of the degree-two label each have three
original ports into \(F\). The residual neighbor of the
degree-one label is a third core and has at least two.
All three cores belong to \(S\). Their eight original
ports at \(F\) leave no other core with two such ports,
so \(S\) again consists of exactly three cores.

For a three-port pattern on three cores, the eligible
graph is the complete bipartite graph on those cores
and their two eligible labels. Each core has exactly
one forbidden residual port. This covers both
\((2,1,0)\) and \((1,1,1)\).

The only way to have four cores is the three-port
pattern \((1,1,1)\). Its three eligible labels have
degree three, and every core has positive eligible
degree. The eligible graph is the complete four-by-three
graph with one incidence deleted at each label. Up to
permuting the cores and labels, those deletions have
core multiplicities \((1,1,1,0)\) or \((2,1,0,0)\).
These are the last two residual forms, before assigning
layers and the reserved colors.

### Layer assignments for the remaining forms

The four-core form with eligible degrees \((3,3,2,1)\)
is impossible. The core of eligible degree one has two
residual forbidden ports at different labels. Each label
has at least one free reserved color, and both must offer
the same single color, say \(C\), since the core has at
most one original forbidden port left to reserve. It
reserves \(C\) at the third label. This core therefore has
three original forbidden ports, and the other three cores
have at least two each, totaling nine. All labels of \(F\)
have degree three and there is no shared outside coordinate
there. The two labels offering \(C\) must both use the
other two reserved colors \(A,B\). The third label uses
\(C\) and one of \(A,B\), say \(B\); it offers \(A\) at its
residual neighbor, the core of eligible degree two.
That core must reserve \(A\) at one of the first two
labels. The four remaining reserved ports at \(F\) belong
to the two cores of eligible degree three. Three of
the four have color \(B\), which cannot occur twice at a
core. This is a contradiction.

The checker `check-fourth-hall-layers.py` reproduces this
exclusion and enumerates the other layered descriptions.
It assigns layers to eligible labels, assigns residual
and original forbidden incidences, and checks at most
two ports per layer per core. It then tests the color
conditions within the forbidden labels, allowing reserved
incidences outside the deficient set. It quotients the
surviving descriptions by relabeling cores, eligible
labels and layers. It does not impose any boundary
conditions at eligible labels beyond the original
residual graph.

| Cores and residual form | Eight original ports at \(F\) | Nine original ports at \(F\) |
| --- | ---: | ---: |
| Three cores, \((2,1,1)\) | 0 | 3 |
| Three cores, \((2,1,0)\) | 6 | 6 |
| Three cores, \((1,1,1)\) | 12 | 12 |
| Four cores, eligible degrees \((3,2,2,2)\) | 14 | 28 |
| Four cores, eligible degrees \((3,3,2,1)\) | 0 | 0 |

### Recoloring a three-core deficient set with all nine forbidden ports

Suppose \(S\) consists of three cores and contains all
three original ports at each label of \(F\). The ports
into \(F\) form a complete bipartite graph on three cores
and three labels. Freeze a proper exterior coloring and
keep the four outside colors distinct. A full recoloring
of \(S\) exists exactly when its ports outside \(F\) that
allow \(\alpha\) under the frozen coloring have a matching
covering the three cores.

Necessity follows because each core must use \(\alpha\).
For sufficiency, use that matching for \(\alpha\). The
other ports outside \(F\) have degree two at the cores.
A label with \(d\) incidences in \(S\) had at least
\(d+2\) colors allowed under the frozen coloring, since
there are at most \(4-d\) exterior incidences or outside
occurrences. After excluding \(\alpha\), labels with
\(d\ge2\) still allow at least three colors. Color these
edges by [Galvin's bipartite list-edge-coloring theorem](https://kostochk.web.illinois.edu/math581/galvin.pdf),
since the local right degrees are at most three. Add
the remaining edges at labels with \(d=1\) greedily,
using lists of size at least two against at most one
other non-\(\alpha\) edge at each core.

Every core now has three unused colors, all different
from \(\alpha\). Make an auxiliary bipartite graph
between the cores and their unused colors. It has
maximum degree three, so a proper three-edge-coloring
partitions those incidences into three matchings. Assign
one matching to each forbidden label. This colors all
ports at \(F\) with the required unused colors, and no
exterior core ports meet those labels.

In the terminal forms with these hypotheses, write
\(p,q\) for the two eligible residual labels. A maximum
fourth matching uses them inside \(S\), so they both
allow \(\alpha\) against the exterior coloring. Two
cores see both labels, and the third sees at least
one. Hence if any additional label \(z\) of a port of
\(S\) outside \(F\) allows \(\alpha\), match its core to
\(z\) and the other two to \(p,q\), and apply the local
recoloring. This is also a necessary condition when the
exterior stays fixed, since three cores need distinct
labels for \(\alpha\).

The exterior residual graph after the first three
reservations can sometimes provide such a \(z\). Its
cores have degree three, since all forbidden residual
ports are at \(S\), and its right degrees are at most
three. For three forbidden residual ports, \(p,q\) have
no exterior residual incidences. Thus any additional
\(z\) with exterior residual degree at most two can
be avoided by an exterior covering matching, by Hall's
degree count. For four forbidden residual ports, \(p,q\)
have at most one exterior residual incidence in total.
In that case exterior residual degree at most one at
\(z\) suffices for the same count after deleting
\(p,q,z\).

In either case arrange the exterior matching to cover
every exterior right label of degree three. To do so,
start an alternating search from any uncovered label of
degree three, moving along unselected ports to cores
and selected ports back to labels. If it can release a
label of degree at most two, exchange along that path.
Otherwise \(m\) reached labels have only \(m-1\)
selected ports and \(2m+1\) unselected ports. Every
core reached by an unselected port sends its selected
port into the reached set, and can supply only two
unselected ports. This gives at most \(2(m-1)\), a
contradiction. The exchange avoids \(p,q,z\) because
their exterior residual degrees are below three and
they were already absent from the matching. The exterior
then uses \(\alpha\) on this matching and the two free
colors on its residual graph of maximum degree two.
The local recoloring completes the three-core set.

### The saturated three-core forms can always be recolored

Keep all first-three reserved incidences at \(S\) fixed.
Also freeze any exterior reserved ports at \(p,q\), so
their exterior residual degrees do not change. There
are at most three such frozen ports, since \(S\) has at
least five ports at \(p,q\). Choose a label \(z\) outside
\(F\cup\{p,q\}\) with a port at \(S\). Such a label
exists because each core has three ports outside \(F\).

We can lower exterior residual degree at \(z\) from
three to two. In the exterior, start an alternating
search from \(z\), using colors allowed and unused there.
For a root of exterior residual degree \(k\), at most
\(4-k\) other incidences can block colors, so for
\(k=3\) at least two of the three colors are available.
Follow a residual incidence to an exterior core and
then its reserved incidence of an available color. An
endpoint can be vacated if it is outside \(\{p,q,z\}\)
and its exterior residual degree is below three.
Otherwise pass through a reached label of exterior
residual degree three by vacating its unique reserved
port. Such a reached label has four exterior ports,
so all three reserved colors are allowed there after
vacating that port.

For a failed search, let \(m\) be the number of reached
labels other than \(p,q,z\). Each has three exterior
residual ports, and each incident core would offer
all three of its reserved ports. These ports can
only end at the \(m\) reached labels, at the at most
three frozen ports, or at the root, which has at most
one exterior reserved port if \(k\ge2\) because it has
a port at \(S\). The \(3m\) residual ports meet at least
\(m\) cores, giving \(3m\le m+4\). If \(m>0\), even
one of its labels meets three distinct exterior cores,
which offer nine reserved ports into at most six slots
since \(m\le2\). Hence \(m=0\). For a degree-three root,
its three exterior neighbors offer at least six ports,
none of which is at the root because the candidate
colors are unused there. This exceeds the three frozen
ports. The successful search reduces the root's
exterior residual degree to two. In fact one can
prescribe either available color for the initial step:
its three candidate ports could all be blocked at
\(p,q\) only if a single color were used three times
on those two labels, which is impossible.

For three forbidden residual ports, this already suffices
for the exterior covering and local recoloring just
proved. It also suffices for four forbidden residual
ports if \(p,q\) have no exterior residual incidences.
Otherwise their combined exterior residual degree is
one, and we seek a label \(z\) of exterior residual
degree at most one. For a degree-two root, the same
failed-search proof gives \(m=0\). The root has at
least one available color, and both of its exterior
residual neighbors offer a port of that color. Failure
requires that color to be reserved at both \(p,q\) by
exterior cores. There can be at most one such color:
in this case \(p,q\) have at most two frozen ports in
total.

If there is no such common frozen color, any extra
label works after the two searches. If there is a
common frozen color \(C\), choose an extra label with
an original \(C\) reservation in \(S\). This exists
because the terminal four-port pattern reserves each
color at each of the three cores, and uses every
one of the colors at most twice at \(F\). No such
reservation at \(S\) can use \(p\) or \(q\) because
\(C\) is reserved there in the exterior. At the
chosen extra label, \(C\) remains unavailable as
long as the reservations at \(S\) are fixed. Any
degree-two root color therefore differs from the
only possible frozen common color. Its search
succeeds and reduces exterior residual degree to
one. The exterior matching and the local recoloring
complete the six-coloring in every saturated
three-core form.

### Three cores with eight local forbidden ports can be recolored

Suppose a three-core deficient set \(S\) has eight original
ports into \(F\), regardless of whether \(F\) has eight or
nine core ports in all. This includes the eight-port
\((2,1,0)\) pattern. All three residual forbidden ports are
in \(S\), and the eligible residual graph is complete on
the three cores and two labels \(p,q\). The forbidden graph
on \(S\) is complete except for one cell \(w,x\). At \(x\)
there is one other blocked color \(C\) besides \(\alpha\),
either from another outside triple or from one reserved
exterior port. Freeze that exterior port if present.
There are at most three frozen exterior ports in total
when the reservations at \(p,q\) are also frozen.

The exterior-only search still works with these frozen
ports: the only change in its count is to include the
possible frozen port at \(x\) alongside those at \(p,q\).
All exterior cores have residual degree three, and
\(p,q\) have no exterior residual incidences. Thus the
search can make any chosen extra label outside
\(F\cup\{p,q\}\) available to \(\alpha\), and the exterior
can be colored as above.

At most two reserved incidences of color \(C\) lie in
\(S\) at labels of \(F\), because \(C\) is blocked at
\(x\). So at least one core has an original \(C\)
reservation on an extra nonforbidden port. Retain one
such reservation, at a label \(r\). Choose a different
core and use the exterior search to free one of its
extra labels for \(\alpha\). This is compatible with
retaining \(C\), since the search keeps all reservations
at \(S\) fixed and the exterior residual colors do not
include \(C\). Choose the local \(\alpha\) matching to use
an extra and both \(p,q\), keeping the retained \(C\) port.
If the core \(w\) has an eligible extra other than the
retained port, prefer using \(\alpha\) there.

A local degree-one label can have a list of only two
colors after excluding \(\alpha\) if it allowed
\(\alpha\) originally. Call such an edge weak. There is
at most one uncolored weak edge per core. The full
forbidden rows have just one extra nonforbidden port.
If both extras at \(w\) qualified and neither were the
retained port, the \(\alpha\) matching would use one of
them. After precoloring \(\alpha\) and the retained
\(C\) port, precolor the remaining edges at label \(r\).
If \(r\) has local degree \(d\ge2\), their lists have at
least \(d\) colors after excluding \(\alpha,C\), enough
to give them distinct colors. Next precolor the weak
edges. Their lists have at least two colors and they
must avoid at most the single non-\(\alpha\) color
already precolored at their core. Their degree-one
labels are distinct and have no other local edges.

For the remaining edges use the
[Borodin–Kostochka–Woodall bipartite list-edge-coloring theorem](https://kostochk.web.illinois.edu/docs/old/jctb97bw.pdf).
At \(p,q\) each list had at least four colors other
than \(\alpha\), and the right degree is now two.
At most two non-\(\alpha\) precolorings at the core
reduce such a list, each also reducing the remaining
core degree, originally at most three after assigning
\(\alpha\). Any other label with remaining edges is
outside the precolored labels, has right degree at
most two, and offered at least three colors other
than \(\alpha\) before the precoloring. Its core has
at most one precoloring if an extra still remains,
since any two precolorings must have occupied both
extras at \(w\). Thus these lists also meet the maximum
of the endpoint degrees. The theorem completes the
nonforbidden ports.

It remains to color the forbidden ports with
the unused colors at each core. The row sizes
are three, three and two. The missing cell is
at \(w,x\), and \(C\) is the only non-\(\alpha\)
color blocked at \(x\). At most two rows require
\(C\), since at least one row already uses
\(C\) on a nonforbidden port.

If \(w\) does not require \(C\), append a dummy
occurrence of \(C\) to that row. In the auxiliary
graph of rows and required colors, color the
edges with three column colors by König's theorem.
Permute columns so the dummy occurrence is at
\(x\), then delete it. The result uses no \(C\) at
\(x\). If \(w\) already requires \(C\), append a
fresh dummy color instead and obtain the same
three-column coloring. Let \(a\) be the column
of the dummy edge. If \(C\) uses \(a\), take a
column color \(b\) unused by \(C\), which exists
because \(C\) has degree at most two. Exchange
\(a,b\) on the component starting at \(C\) in the
auxiliary graph. The dummy edge cannot belong
to that component: otherwise the path would
have two endpoints on the color side, both
starting with column color \(a\), contradicting
bipartite parity. Thus the exchange frees column
\(a\) at \(C\) without moving the dummy. Again
permute columns to put the dummy at \(x\) and
delete it. This completes the coloring when eight forbidden ports lie in the three-core set.

### A three-port rotation completes the remaining forms

Consider the three-residual-port terminal pattern
\((1,1,1)\). Let \(S\) be a minimal deficient set.
All three forbidden residual ports meet \(S\), and each
of its \(|S|-1\) eligible right labels has all three
residual neighbors in \(S\). Write \(P\) for those
eligible labels.

Suppose a core \(u\) of \(S\) has one residual forbidden
port and two original forbidden ports in all. Write
\(ux\) for the residual forbidden port and \(uy\) for
its other forbidden port, reserved in color \(A\).
At \(x\), at least one of the first three colors is
allowed and unused because the fourth outside
occurrence and the residual port leave only two
slots to block them. Every available color must
already be reserved at \(u\) into \(F\) in the terminal
pattern. Thus \(A\) is available at \(x\). At \(y\)
at least one first-three color \(B\) is available
for the same degree reason: \(y\) also has one
residual port and the fourth outside occurrence.
Since \(A\) is used at \(y\), we have \(B\ne A\).
The \(B\) reservation of \(u\) is a port \(uz\)
outside \(F\). The rotation moves \(A\) from \(uy\) to
\(ux\), moves \(B\) from \(uz\) to \(uy\), and frees
\(uz\) for \(\alpha\). If \(z\) lies outside \(P\), the
following exterior search makes \(\alpha\) available there.

The label \(z\) cannot be either of the two eligible
residual neighbors of \(u\), since the incidence to
each is already residual. In a three-core set those
are all of \(P\). In a four-core set a rotation can
instead end at the unique label of \(P\) missing from
that core's residual row. That case needs a different
local recoloring below.

Freeze the first-three reservations within \(S\),
and all exterior reservations into \(P\cup F\).
For \(|S|=3\) with six or seven original forbidden
ports, at most three exterior reserved ports meet
\(F\), and at most two meet \(P\), for a total of
at most five frozen ports. For \(|S|=4\), at most
one exterior reserved port meets \(F\) and at most
three meet \(P\), for a total of at most four.
The exterior residual graph is cubic on its core
side and has maximum degree three on the other
side, with no residual incidence at \(P\cup F\).

If \(z\) has exterior residual degree three, start
the exterior-only search to lower it to two, with
all the indicated ports frozen. The root has at
least two available colors and three exterior
neighbors. At a failed search the \(m\) reached
labels other than the root and frozen labels
have three exterior residual ports each and
just one exterior reserved port. They offer
at least \(3m\) reserved ports into at most
\(m+5\) slots, so \(m\le2\). If any such label
is reached, its three distinct exterior neighbors
offer nine ports, exceeding \(m+5\le7\).
If none is reached, the root's three neighbors
offer at least six ports into at most five frozen
slots. Both are contradictions. Thus we can
lower the degree of \(z\) to two.

Choose the exterior covering matching for
\(\alpha\) to avoid \(z\) and cover all exterior
labels of degree three, then use the two free
colors on the exterior residual graph. Apply the
rotation within \(S\) and give \(uz\) color
\(\alpha\). The other cores of \(S\) can be matched
with \(\alpha\) to \(P\) by minimality of \(S\).
Every label in \(P\) then has two remaining
residual ports, and every forbidden label at
most one. The two free colors complete the
interior residual graph. At \(z\) there is no
remaining interior residual port, so the interior
and exterior colorings agree at the boundary.

For three cores with six or seven original
forbidden ports, some core has exactly two such
ports and each core has one residual forbidden
port. Its two eligible labels are all of \(P\),
so the rotation completes every remaining
three-core form.

### The complete four-by-three boundary also gives a repair

In the four-core form, suppose none of the sparse
cores with a forbidden residual port can use the
preceding rotation to free a port outside \(P\).
At each such core a candidate rotation exists:
its single forbidden reservation has the only
available color for its forbidden residual port,
and its reserved forbidden label has an available
second color. Thus that second color must be on
the missing incidence to \(P\), making that incidence
an original port. If all three cores with forbidden
residual ports are sparse, the original incidence
graph from \(S\) to \(P\) is therefore complete. The
following repair works whenever it is complete,
including when one of those cores is full.

Every core then has exactly three ports outside
\(P\), consisting of original forbidden ports and
at most one extra port outside \(F\cup P\). There is
at least one such extra since the four cores have
at least twelve ports outside \(P\) and at most
nine into \(F\). Choose one, at label \(z\), and use
the exterior-only search above to make \(\alpha\)
available there. This search does not need the
rotation at its interior endpoint; it only needs
a port at \(S\) and frozen reservations at \(S\).
All exterior residual incidences still avoid
\(P\cup F\). Match and color the exterior as before.

Give the chosen extra port color \(\alpha\) and
keep the old reserved colors on the other extra
ports and on the reserved ports into \(F\). At
least two of the three original reserved colors
occur among these kept incidences into \(F\),
since there are at least five such incidences
and each color can occur at most three times.
If one of these colors is still missing among
the kept ports, give it to a residual forbidden
port where it is allowed and unused. Such a port
exists: each forbidden label has one residual
port, the color is unused by all kept ports at
\(S\), and at most one of the three labels has
another blocked incidence, counting the outside
occurrences other than \(\alpha\) and the exterior
core incidences. The missing color is also
unused at each of the cores on its already
colored ports. Give the other residual forbidden
ports the two free colors, using both. They
are at distinct labels and at distinct cores.

Now each core needs exactly three colors at
the complete boundary \(P\). Each of the six
colors is already used at least once outside
\(P\) within \(S\), so no color is needed by more
than three cores. As in the three-core repair,
form the bipartite graph of cores and their
needed colors. A three-edge-coloring of this
auxiliary graph assigns one matching to each
label of \(P\). The complete boundary contains
all four original ports at each such label,
so no exterior conflict is possible. This
completes the four-core form whenever its
original incidence graph to \(P\) is complete.

Consequently, a remaining four-core obstruction
must have exactly one core with three original
forbidden ports. That core has two eligible
residual ports and its remaining nonforbidden
reserved port must lie outside \(P\). The other
three cores each have two original forbidden
ports. The original boundary is complete
four-by-three with one missing cell at the
full forbidden core.

### The last missing boundary cell

In the last four-core case, each core has exactly one
extra port outside \(F\cup P\). The full forbidden core
has three forbidden ports and two ports to \(P\); each
of the other three cores has two forbidden ports and
all three ports to \(P\). Of the original ports at
\(P\), nine are residual and the remaining two are
reserved, one at each complete boundary label.

Write \(p_0\) for the boundary label with one missing
cell, at the full forbidden core. The three original
ports at \(p_0\) in \(S\) are all residual. At most one
color is blocked there by the exterior, and it cannot
be \(\alpha\) because \(p_0\) was eligible for that color.
It cannot be a free color either, since \(p_0\) has no
exterior residual incidence. Call the blocked
first-three color \(D\), or choose any first-three
color if none is blocked.

Each first-three color is originally reserved at all
four cores and at most twice at \(P\). Thus each of
them has at least two reserved incidences outside
\(P\). Choose an extra port not reserved in color
\(D\), if any; if all four extras use \(D\), choose
any of them. Use the exterior search to free that
extra label for \(\alpha\), and color the chosen port
with \(\alpha\). Keep the first-three colors on all
other ports outside \(P\) that already carry them.
Each first-three color still appears at least once
outside \(P\), and \(D\) appears at least twice.
Use both free colors on the three forbidden residual
ports, which have distinct cores and labels and no
exterior residual conflict.

In the auxiliary core-color graph for the colors
still needed at \(P\), each core has degree three
except the full forbidden core, which has degree
two. Each color has degree at most three because
it appears at least once outside \(P\), and \(D\)
has degree at most two. Add a dummy edge at the
degree-two core and use the same dummy-column
exchange as for three cores with eight local
forbidden ports. If the core does not need \(D\),
the dummy can have endpoint \(D\). If it does,
use a new dummy endpoint and exchange the dummy
column with an unused column at \(D\). The alternating
path cannot move the dummy edge by parity. Assign
the dummy column to \(p_0\) and delete the dummy.
This colors \(P\) without conflict at \(p_0\), and the
other two boundary labels have no exterior ports.

This resolves the final four-core form. Therefore
in the regular core-and-outside model, **four
outside triples can always be assigned distinct
colors in a proper six-coloring**. Combined with the
two-outside result and ordinary bipartite edge
coloring for zero outside triples, this settles
all instances of this model with at most four
outside triples. It leaves the general MO question
open.

### Four specified reservations in a larger outside set

The four-outside theorem also reserves any four specified
outside colors in a larger regular core model. Temporarily
remove all other outside triples. If there are \(n\) private
labels per layer and \(m\) cores, the deficit of degree
slots across the private labels in each layer is
\(D=4n-2m-4\), which is the same even number in all layers.
Add \(k\) dummy cores, choosing \(k\ge4\) large enough
that \(2k-D\) is nonnegative and divisible by four.
Add \((2k-D)/4\) fresh private labels in each layer,
each with four available slots. Together with the old
deficits there are exactly \(2k\) slots in each layer.

In each layer order the slots by label, split the list
in half, and assign corresponding entries of its two
halves to each dummy core. Every label has at most
four slots and the halves have length at least four,
so a core never repeats a label in a layer. Thus the
completed regular model has just the four specified
outside triples. Apply the four-outside theorem and
discard the dummy cores. The four covering matchings
remain legal for their specified triples, and their
residual graph on the original ports has maximum
degree two.

### A fifth specified reservation can miss at most one core

Let \(F\) be the three labels of a fifth distinct outside
triple. Start with the four reservations and residual
degree bound above. We can keep the bound and reduce
every label in \(F\) to residual degree at most one.

Start the alternating search at a label in \(F\) of
residual degree two. Follow an unreserved port to a
core, then a reserved port of a color allowed and
unused at the starting label. As before, pass through
a reached label by vacating its selected port if
removing that port would exceed its residual bound.
The bound is two outside \(F\) and one at labels of
\(F\) already brought down to one. A label outside
\(F\) after vacating has at least three residual
ports, leaving at most one degree slot to block
a color. At a protected label inside \(F\) after
vacating, there are two residual ports and the
fifth outside occurrence, again leaving at most
one degree slot to block a color among the four
reserved colors. The starting label also has
two residual ports and that outside occurrence.
Thus in every case at least three of the four
colors are available for the next step.

Suppose no endpoint can be vacated without
exceeding a bound. Let \(m\) count reached
protected labels outside \(F\), and \(f\le2\)
those inside it, excluding the start. Together
with the start, there are \(2m+f+2\) residual
ports into the reached labels. They meet at
least \(m+1+\lceil f/2\rceil\) cores, each offering
at least three reserved ports. The reached
labels can receive at most \(2m+2f+1\) reserved
ports, since each protected label has at most
two and the start has at most one. For each
\(0\le f\le2\),
\[
3(m+1+\lceil f/2\rceil)>2m+2f+1.
\]
This contradiction gives a successful path.
Its exchanges keep the enforced bounds and
reduce the root's residual degree to one.
Repeat for each of the three labels.

At most three residual ports are then forbidden
for the fifth color. A set of \(q\) cores with
Hall deficiency \(d\) for that color has at least
\(2q-3\) eligible incidences into at most \(q-d\)
labels, each of degree at most two. Therefore
\(2d\le3\) and \(d\le1\). This holds for any five
specified distinct outside triples in the model.

### Simultaneous degree bounds for the last two colors

With six specified outside triples, reserve the first four
colors. Let \(U\) be the union of the labels forbidden to
the last two colors. The first four reservations can be
adjusted so every label of \(U\) has residual degree at
most one, and all other labels still have residual
degree at most two.

Use the same search as for the fifth color, protecting
the bound of one at every previously reduced label of
\(U\). Every such label has an outside occurrence from
one of the last two triples, so at least three reserved
colors remain available at each stage as before. In a
failed search, let \(m\) count reached protected labels
outside \(U\) and \(f\le5\) those in \(U\) other than the
start. The earlier capacity calculation gives
\[
3(m+1+\lceil f/2\rceil)\le2m+2f+1.
\]
With \(0\le f\le5\), this is possible only for
\(m=0,f=4\), and then it is equality.

In this equality case, the start has two residual
ports and one reserved port, and each of the four
other reached labels has one residual port and two
reserved ports. The six residual ports meet exactly
three cores, with two ports per core. Each of those
cores offers exactly three of its four reserved
colors, and all nine reserved ports at the reached
labels must be offered.

Write \(C\) for the reserved color at the start. At
its two distinct residual neighbors, the three
available colors from the start exclude \(C\).
The other residual port of each of those two cores
ends at a different reached label, since each
has residual degree one. The three colors offered
from each of these labels must also exclude
\(C\); otherwise the corresponding core would
offer four colors. The reserved port left in
place at each such label after the planned
vacating step therefore has color \(C\).
Together with the start, there are at least
three reserved \(C\) ports in the reached set.
But the two start neighbors do not offer \(C\),
and the third core can offer at most one such
port. This contradicts that all nine reserved
ports are offered. The search thus always
reduces the starting label.

The remaining graph has core degree two and
maximum right degree two. Each component is
a cycle or a path whose endpoints are labels.
The last two outside colors extend over this
graph exactly when a label forbidden to both
has degree zero, and no path has two endpoints
forbidden to the same one of the two colors.
Cycles have no forbidden labels. Paths have
even length, so their two end edges must have
opposite colors. In particular, if the two
forbidden sets are disjoint, at most two paths
obstruct the final coloring for any result of
this degree-reduction procedure.

### A single shared forbidden label can be cleared

Suppose the two unreserved outside triples share exactly
one layer-label vertex \(x\). After reducing every label
of their forbidden union to residual degree at most one,
we can reduce \(x\) further to degree zero. If it has
degree one, start the alternating search at its sole
residual port. The two outside occurrences and one
residual port at \(x\) leave at most one blocker among
the four reserved colors. Every other reached label
again offers at least three colors after vacating.

In a failed search, let \(m\) be the number of reached
protected labels outside the forbidden union and \(f\)
the number inside it other than \(x\). Here \(f\le4\).
The reached labels have \(2m+f+1\) residual ports and
at most \(2m+2f+1\) reserved ports. Hence
\[
3(m+\lceil(f+1)/2\rceil)\le2m+2f+1.
\]
The only candidates are \((m,f)=(0,1),(0,3),(1,3),(0,4)\).

If \(m=0\) and \(f=1\) or \(3\), the capacity bound
forces every reached core to have both residual
ports in the reached set. When \(f=1\), its single
core has no place for its three offered reservations
in the two reached labels. When \(f=3\), each of the
two reached cores has at most two other labels to
receive three offered reservations. Both fail.

For \((m,f)=(1,3)\), equality forces three cores, each
with two residual ports in the set and offering
exactly three colors, and every reached reserved
port is offered. Each reached label of residual
degree one has exactly one unavailable active
color when expanded. At the root this color is
the color of its original reservation; at other
labels it is the reservation left in place after
vacating. The one degree-two label likewise leaves
one reserved color in place, which must be the same
unavailable color at its two residual neighbors.
If one of those neighbors is the root core, the
root and the degree-two label both hold that
unavailable color, but only the third core can
offer it. If neither is the root core, each of
the two neighbors has another degree-one residual
label. Both of those labels and the degree-two
label hold their common unavailable color, which
only the root core can offer. Both violate equality.

For \((m,f)=(0,4)\), equality forces three cores
offering three colors each. The four degree-one
labels other than the root each have two reserved
ports, and the root has one. Two cores have two
residual ports in the set, while one has just one.
The latter core must reserve at three of the four
labels where it has no residual port. In fact it
must omit the root: each of the two cores with
two residual ports offers a reservation at all
three remaining labels, and the root has only
one reservation. In particular the root core has
two residual ports.

Explore all first steps before expanding any
reached label. The root core offers one port at
each of the three reached labels other than its
two residual labels. The other core with two
residual ports has both at these first-step labels.
At each, the original port at the root core is
the one to be vacated, so the reserved port left
in place belongs to the third core. To offer only
three colors at its two residual ports, the second
core would have to see the same unavailable color
at both labels. The two reserved ports of the
third core cannot have that same color. This
rules out the final equality case and clears \(x\).

### Two shared labels can both be cleared

Suppose the two unreserved outside triples share two
labels, leaving just two other labels in their forbidden
union. After the simultaneous degree reduction, start
a clearing search at a shared residual leaf \(x\).
At the root, and after the planned vacating step at
any later reached label, at least three reserved
colors are available. This holds also at the other
shared label \(y\), even if it is protected with
residual degree zero: its two outside occurrences
and its one port after vacating leave at most one
slot that blocks a reserved color.

As above, let \(m\) count reached protected labels
outside the forbidden union and \(f\le2\) count its
reached unshared labels. If \(y\) is not reached, the
count for a single shared label applies, and the
only possible failure with \(f\le2\) is \((m,f)=(0,1)\).
That case was excluded by the incidence count.

If \(y\) is reached and still has residual degree one,
it has at most one reserved port and offers all
four colors after vacating. The reached labels
have \(2m+f+2\) residual ports and at most
\(2m+2f+2\) reserved ports. The lower bound
\(3(m+\lceil(f+2)/2\rceil)\) on offered ports permits
only \(m=0,f=2\) with equality. But a core incident
to the residual port of \(y\) offers four, exceeding
the equality bound. Thus we can always clear a
first shared leaf.

For the second clearing, suppose the already
cleared label \(y\) is reached. The count is now
\[
3(m+\lceil(f+1)/2\rceil)\le2m+2f+3,
\]
since \(y\) has no residual port and at most two
reserved ports. The candidates are
\((0,0),(0,1),(1,1),(2,1),(0,2),(1,2)\).
The following incidence checks exclude all six.

- For \((0,0)\) and \((0,1)\), even a single
  residual port at a core leaves fewer than three
  reached labels for that core's three reservations.
- For \((1,1)\) and \((0,2)\), the offered-port bound
  allows at most two reached cores. At least one
  has two residual incidences, so among the four
  reached labels it has at most two possible
  reserved incidences.
- For \((2,1)\), equality forces three cores, each
  with two residual ports among the five reached
  labels. Each must offer all three remaining
  incidences. In particular all three would have
  to reserve at \(y\), which has only two core ports.
- For \((1,2)\), equality again forces three cores
  and forces every reserved port at the reached
  labels to be among the offers. The reached
  label outside the forbidden union must have
  two reserved ports. It also has two residual
  ports, at two distinct reached cores. Only
  the third reached core can reserve at it,
  which is impossible.

Thus both shared labels can be kept at residual
degree zero. Each of the final two colors then
has only one remaining forbidden label, so no
path can have two endpoints forbidden to the same
color. In particular, a regular core model with
six outside triples is six-colorable with all
outside colors distinct whenever two of its
outside triples share two coordinates. Use that
pair for the last two colors.

### Clearing a designated forbidden leaf for the fifth color

After the four reservations have left residual degree at
most one at the fifth color's three forbidden labels
\(F\), we can clear any one specified label of \(F\).
If it has a residual port, start the clearing search
there, protecting the bound one at the other two labels.
There are at least two available reserved colors at
the start, and at least three at every other reached
label after the planned vacating step.

In a failed search let \(m\) count reached labels outside
\(F\) and \(f\le2\) count reached labels in \(F\) other
than the start. They have at most \(2m+2f+2\) reserved
ports. The reached labels other than the start have
\(2m+f\) residual ports and their incident cores offer
at least three reserved ports each.

If \(f=0\), and those \(2m\) ports meet more than \(m\)
cores, the offers exceed \(2m+2\). If they meet exactly
\(m\) cores, all those cores have both residual ports
there. The start must meet a different core, offering
at least two further ports. This is impossible for
\(m>0\), and for \(m=0\) the start's available colors
cannot lead back to a reserved port at the start.

If \(f=1\), the offers number at least \(3(m+1)\),
so \(m\le1\). There would then be at most three
reached labels including the start. A core offering
three colors at a reached residual incidence cannot
send them to only the other two labels.

If \(f=2\), the same bound gives \(m\le3\).
For \(m=0\) the preceding incidence argument
still applies. For \(m=1\) there are four reached
labels. Every core meeting a residual port away
from the start offers three colors, so each must
meet just one of these four labels by a residual
port. The four residual ports away from the start
would therefore require twelve offers into at
most eight slots. For \(m=2,3\), the ports away from
the start must meet exactly \(m+1\) cores, or their
offers exceed capacity. Those cores use both of
their residual ports away from the start. The
root core is additional and offers two more ports,
making at least \(3(m+1)+2>2m+6\). This also fails.
Thus the search clears the chosen label.

### A short path is the only remaining fifth-color obstruction

With at most two forbidden leaves, the fifth color is
available on a covering matching unless both leaves
are the endpoints of one residual path. Every other
path and cycle admits the two-edge-coloring. On the
exceptional path, omit an edge at any chosen core
and color the two halves so the forbidden endpoints
avoid the fifth color. Each half alternates, and one
can choose which of the chosen core's two edges to
omit so that the missing color there is the fifth.
For example, orient the path from the first forbidden
endpoint. Its first edge must receive the free color,
so the edge entering each core would have that
color along the alternating prefix. Omit the edge
leaving the chosen core, leaving the free color at
that core. The suffix is colored from the other
endpoint. This gives a proper five-reservation and
one-free-color partial coloring without a separate
degree-balancing step.

The distinct-blocker bound from the omitted-position
argument applies to this partial coloring with the fifth
specified triple as the only outside vertex of its color.
Any further outside triples may still be uncolored.
In particular, a core on the exceptional path that
has at most one original port into the fifth forbidden
set allows a repair after rotating its omitted port.
There are at most nine original ports into that set.
Hence an exceptional path with at least five cores
always has a repair. Failure of these repairs leaves
a path on at most four cores, each with at least two
original forbidden ports.

### A failed second leaf clearing has bounded reach

After clearing one fifth-color forbidden label \(z\),
protect its residual degree zero while trying to clear
one of the remaining leaves \(x\). If the search fails,
it must reach \(z\): without it the earlier clearing
argument applies. The label \(z\) contributes at most
three reserved ports and no residual port. Let \(m\) be
the number of reached labels outside \(F\) and let
\(f\) indicate whether the other forbidden leaf \(y\) was
reached. There are \(2m+f\) residual ports at nonroot
labels, each offering at least three colors at an
incident core. The root offers at least two. The
reached labels hold at most \(2m+2f+5\) reserved ports.

If \(f=0\), the normal labels have \(2m\) residual ports.
If they meet exactly \(m\) cores, the root must meet
a different core, giving at least \(3m+2\) offers.
Otherwise they already give at least \(3m+3\).
Thus \(m\le3\). For \(m=0\) the two root offers
cannot both go to the only other reached label
\(z\). For \(m=1\) a normal neighbor has fewer than
three reached labels available to reserve. For
\(m=2\) all four normal residual incidences must be
at different cores, since a core with two such
incidences among four labels cannot offer three in
the set. Their twelve offers exceed capacity. For
\(m=3\) the six incidences fill the residual ports
of exactly three cores. Each offers to all three
other labels, including \(x\), but \(x\) has only
two reserved slots. This excludes \(f=0\).

For \(f=1\), the nonroot ports meet at least \(m+1\)
cores, so \(3(m+1)\le2m+7\) and \(m\le4\).
For \(m=0\) there are just three reached labels
and a neighbor of \(y\) cannot offer three ports
among the other two. For \(m=1\) the three nonroot
residual incidences must be at distinct cores,
since each core offers three and has at most
four reached labels. Equality then requires
two reservations at the normal label. Its two
distinct residual neighbors leave just one
possible reached core to supply them.

Thus failure reaches both \(y,z\) and two to four
normal labels. The case \(m=4\) has a specific
residual structure. Equality forces all nine
nonroot residual incidences onto five cores,
with exactly three offers from each core.
The root's port must be the tenth residual
port at those same cores, since a new core
would supply further offers. Each of the five
cores has a single blocked reserved color across
its incident reached labels. A normal label
after vacating has one reservation left, so
both its residual neighbors have the same
blocked color. The residual components are
therefore one path from \(x\) to \(y\) and some
cycles, with a constant blocked color on each.

For a cycle on \(l\) cores, its \(l\) normal
labels each hold that blocked color, which
must be offered by cores outside the cycle.
Thus \(l\le5-l\), so each cycle has exactly
two cores. If the path has \(k\) cores, the
held blocked color at \(y\) and at its \(k-1\)
normal labels gives \(k\) occurrences, each
supplied from outside the path. Consequently
\(k\le5-k\), so \(k\le2\). Since the remaining
cores occur in pairs on cycles, \(k=1\). Thus
the extreme case is a one-core forbidden path
and two two-core cycles.

### Transferring the fifth-color omission to an exterior core

Let \(S\) be the cores on the exceptional residual path,
with forbidden endpoints \(x,y\) and internal labels
\(P\). At the endpoint core \(u\) of \(x\), choose a
reserved color \(B\) allowed and unused at \(x\). Suppose
its old port \(uz\) has label \(z\) outside \(F\cup P\).
Moving \(B\) to \(ux\) frees \(uz\) for the fifth color
\(\alpha\). There is no other residual port from \(S\)
at \(z\), since the entire residual component of \(S\)
is the exceptional path.

If \(z\) is outside the exterior residual graph or
belongs to one of its paths, choose an exterior
covering matching for \(\alpha\) that avoids \(z\).
This is possible on a path by matching away from
\(z\) along both halves. Every other exterior
component can be matched on its core side. Within
\(S\), use the matching omitting \(u\) and then
give it \(uz\). This reserves \(\alpha\) at every
core, and the five-reservation balancing theorem
handles the unreserved ports.

If \(z\) lies on an exterior cycle, either incident
core \(w\) can be chosen to use \(\alpha\) at \(z\)
in the exterior two-coloring. Color the original
exceptional path with its omission at \(u\), so
\(ux\) has the sole free color and the other
residual port of \(u\) is omitted. After moving
\(B\) to \(ux\), give the free color to that other
port and assign \(\alpha\) to \(uz\), omitting the
former \(\alpha\) edge at \(w\). This is proper:
the old omitted label has no free-colored edge
because its only other path incidence uses
\(\alpha\), or it is the forbidden end label of
a one-core path. At \(z\) the two \(\alpha\) ports
have simply been exchanged. Thus the original
omission has moved to \(w\).

If either exterior neighbor of \(z\) has at most
one original port into \(F\), choose that core
as \(w\). The distinct-blocker bound over rotated
omissions completes the fifth reservation.
Hence a failed repair of this type requires
an exterior cycle label with two neighbors
each having at least two original forbidden
ports. If the exceptional path has at least
three cores and all its cores already have
two original forbidden ports, this would
require at least ten such ports in total.
There are at most nine. In those cases every
available endpoint rotation to a label
outside \(F\cup P\) gives a full fifth
reservation.

### The endpoint count removes the four-core fifth-color path

Consider the partial coloring that omits an edge at an
endpoint core \(u\) of the bad fifth-color path and gives
the free color \(\gamma\) to the forbidden end edge at
\(u\). Among the colored ports at \(F\) outside \(u\),
\(\gamma\) occurs at most once: only the other forbidden
endpoint can use it.

If \(u\) has exactly two original ports into \(F\),
the omitted-position count gives a complete repair.
Otherwise, suppose every rotation and every subsequent
two-color repair fails. At least four positions are
attainable by rotations, and at most two of those
positions can allow the missing fifth color: three
would require nine blockers outside \(u\), where there
are at most seven. Thus exactly four positions are
attainable, two of them forbidden. The local palettes
at these four positions are identical sets of size
three. In fact their union, excluding the missing
color which cannot be available, consists of the
three colors assigned to the other reachable
positions. Each individual palette has size at least
three. The original forbidden position colored
\(\gamma\) is one of the two reachable forbidden
positions. Therefore the common palette contains
\(\gamma\). The two eligible omissions would require
two independent \(\gamma\) blockers outside \(u\),
contradicting the bound of one.

A four-core bad path cannot have three original
forbidden ports at both endpoint cores and at least
two at both interior cores, since there are at most
nine in total. So every four-core path is repairable.

### A three-core fifth-color path can also be repaired

It remains on three cores to consider endpoints with
three original forbidden ports and a middle core with
two or three. Call the cores \(S\), and let \(p,q\) be
the two internal residual labels. They have no exterior
residual incidences. The residual path can match any
two of its three cores to \(p,q\).

Choose an extra nonforbidden port outside \(\{p,q\}\)
at one of the cores, with label \(z\). Start with a
proper two-coloring of the exterior residual graph.
If it uses the fifth color at \(z\), omit that port
at its exterior core. This makes the fifth color
available at \(z\) for local recoloring. The exterior
omission can later be repaired by the distinct-blocker
argument: at most one original forbidden incidence
lies outside \(S\), so the new omitted core has
at most one. Preassign the fifth color on the chosen
extra port and use \(p,q\) to cover the other two cores.

If the middle core has three original forbidden
ports, the entire set of nine lies in \(S\).
The earlier three-core boundary recoloring applies
with this fifth-color matching and the same frozen
exterior, even if the exterior has the one omitted
port. It gives the needed local completion.

If the middle core has two original forbidden ports,
the forbidden graph on \(S\) has one missing cell.
At its label at most one other color \(C\) is blocked
by a colored outside occurrence or a single exterior
reserved port. If this color exists, it is one of
the first four and has at most two reserved incidences
into \(F\) within \(S\). If none is blocked, choose
one of the first four colors with at most two such
incidences, possible since there are only six reserved
incidences at \(F\) within \(S\). At least one core has
a \(C\) reservation outside \(F\).
Retain one such reservation. It
can lie at an extra label or at \(p,q\). In the
latter case it is not one of the original residual
ports, so it does not conflict with the matching on
the path. In the former case choose the fifth-color
extra at a different core, which exists because
both endpoint cores have an extra. As before,
prefer the extra at the middle core when it is
available and does not displace the retained port.

The nonforbidden local list-coloring argument for
eight forbidden ports still applies, with two
minor changes. First, \(p,q\) can have local degree
two instead of three, so a label of original
local degree \(d\) there has at least \(d+1\) colors
after excluding the fifth. After its fifth-colored
port is assigned, its remaining degree is \(d-1\).
Second, if the retained \(C\) port lies at \(p\) or
\(q\), do not precolor the remaining edges at that
label. It has local degree three, and losing the
retained color decreases both its list size and
its remaining degree by one. In this case the
retained port cannot be at the middle core because
that core has residual ports at both labels.
Precolor the weak private ports as before. At
a label \(p,q\) that does not retain \(C\), a core
with \(k\le2\) non-fifth precolorings has lists
of size at least \(d+1-k\), which dominate
both \(3-k\) and \(d-1\). At the label retaining
\(C\) the bound is \(3-k\), which also dominates
its remaining right degree one. The extra labels
have exactly the earlier list bounds. This gives
the nonforbidden coloring. The same dummy-column
exchange at the missing forbidden cell completes
the forbidden ports because one local core
already uses \(C\) on a nonforbidden port.

Thus the three-core repair either fills the
fifth color outright or moves the omission to
an exterior core where the blocker argument fills it.
Only bad paths on one or two cores remain for
the fifth specified color.

## Extending a partial coloring with singly used outside colors

**Extension lemma.** Fix a proper coloring of the outside
triples, and a proper partial coloring of the core ports,
using six colors. Suppose an uncolored port has core
\(u\) and \(u\) lacks a color \(\alpha\) that is used by
at most one outside triple. Then one more port of
\(u\) can be colored, without increasing the number of
uncolored ports at any other core. Every color already
present at every core remains present at every core.

Freeze the colors off \(u\). Each of its six port
labels has an available palette of at least three
colors, since the total degree there is four including
the port of \(u\). The current assignment at \(u\) is
a partial matching from positions to colors. Start at
the chosen uncolored position and follow alternating
paths through available colors and their currently
assigned positions. If any reached position can take
an unmatched color, augment this matching and finish.
Otherwise let \(R\) be the reached set of positions,
\(r=|R|\), and let \(B\) be the union of their palettes.
Every color of \(B\) is assigned to another reached
position, and every reached position other than
the start is so assigned. Thus \(|B|=r-1\), and
\(4\le r\le6\). The omission can be moved to any
position of \(R\) while keeping the set of colors
used at \(u\) fixed.

Let \(F\) be the labels at which the fixed outside
coloring forbids \(\alpha\). There are at most three.
Put \(f=|R\cap F|\), identifying a position with
its distinct label. There are \(r-f\) eligible
omitted positions. If such a position has label
\(v\), then \(\alpha\) is already used off \(u\) at
\(v\), since otherwise it was available for an
augmentation. For any \(\beta\) in the palette at
\(v\), consider the two-color path starting at
\(v\) with color \(\alpha\) when the omission is
there. It cannot reach \(u\), which lacks \(\alpha\):
a path starting at a label with \(\alpha\) and
ending with \(\beta\) has even length, whereas
a path to a core has odd length. Thus the path
depends only on the fixed coloring off \(u\).

If its far endpoint is a core, exchanging the
path is legal, and the omission can receive
\(\alpha\). If the far endpoint is a label, it
would acquire \(\alpha\), so the exchange and
completion are legal unless that label is in
\(F\). Consequently failure at every eligible
position requires at least \(3(r-f)\) distinct
blocking ports into \(F\) off \(u\), all colored
from \(B\). For a given \(\beta\), two distinct
eligible positions start at different
\(\alpha\)-only right endpoints in the fixed
two-color graph. They cannot be endpoints of
the same path, whose right endpoint colors are
opposite, so their blockers are distinct.
Different \(\beta\) also give distinct ports.

At a label in \(F\cap R\), at least three colors
of \(B\) are available, leaving at most
\(r-4\) colors of \(B\) used off \(u\) there.
At any other label in \(F\), at most three
core ports can be colored because there is an
outside occurrence. Thus the blockers number
at most
\[
 f(r-4)+3(3-f) < 3(r-f).
\]
The strict difference is \(3r-9-f(r-4)\ge3\).
This proves that some eligible omission can
be filled after one exchange. In that exchange
the starting label gains \(\beta\) and loses
\(\alpha\), and an endpoint core, if any, gains
\(\beta\) and loses \(\alpha\). Thus no color
other than \(\alpha\) becomes missing at a core.
In particular, every color present at all
cores before the repair is still present
at all cores afterward, because \(\alpha\)
was missing at \(u\).

### Consequences for outside colorings

For any proper outside coloring, it suffices to find
disjoint covering matchings for the colors assigned to
two or more outside triples, avoiding their respective
forbidden labels. Start by coloring those matchings.
Every subsequent omission lies at a core that only
lacks singly assigned or unused outside colors.
The extension lemma fills one more port and preserves
coverage by the already reserved colors. Repetition
finishes the coloring. Conversely, every completed
coloring supplies the covering matchings, because
each core has six ports. Thus this criterion is exact
and has no residual-degree condition.

In particular, when there are at most six outside
triples, assign them distinct colors and start with
all core ports uncolored. The extension lemma applies
until all ports are colored. This proves six-colorability
of the regular core-and-outside model with at most
six outside triples and gives a shorter proof for
the cases with at most four. The unrestricted
MathOverflow question and the repeated-color matching
problem for larger outside sets remain open.

### The exact repeated-color choices for eight outside triples

With eight outside triples, a full six-coloring exists
exactly when either of these reservations is possible.

- One independent triple of outside vertices has a
  covering matching avoiding the labels of all three.
- Two disjoint independent pairs have disjoint covering
  matchings, each avoiding its own pair's labels.

For sufficiency, give the selected class or classes
distinct repeated colors and give all remaining outside
vertices distinct singleton colors. Apply the repeated-color
reduction. For necessity, start from any full coloring
and examine its outside color classes. If there are
fewer than six classes, refine the partition to six by
peeling off singletons. Each class that remains repeated
is a subset of a distinct original repeated class.
Its original covering matching is still eligible. There
are only two size distributions with six classes and
eight vertices, giving exactly the alternatives above.
Thus using fewer than six outside colors yields no
additional possibilities beyond these two reservation
tests.

The second alternative is always feasible at the level
of the outside graph alone: there are always two disjoint
nonadjacent pairs among eight outside triples. To see
this, first classify its large cliques. If no pair in a
clique shares two labels, take any triple in the clique
and group the others by the coordinate at which they
meet it. Two different groups can meet only in the
remaining coordinate. Within each group those remaining
labels are distinct, so if two groups are present each
has size at most one. A single group has size at most
three by the degree bound. Thus this case has clique
size at most four.

If two triples share labels \(a,b\), every member of
the clique uses at least one of those labels. With at
least two triples using both, each label's degree bound
gives clique size at most six. For size six there must
be precisely two triples using both, two using only
\(a\), and two using only \(b\). The latter two groups
must share a third-layer label \(c\) in order that
every cross pair intersect. Labels \(a,b,c\) are
saturated, each with four outside occurrences. The
six triples have two at each of the pairs
\(\{a,b\},\{a,c\},\{b,c\}\). The unsaturated label on
each triple is distinct from the unsaturated labels
of the others, with labels in different layers treated
as different vertices.

Now if there are no two disjoint nonadjacent pairs,
the complement graph has matching number at most one.
Its edges must form a star or a triangle, possibly
with isolated vertices. A star would leave a clique of
at least seven, which is impossible. A triangle leaves
a clique of six by choosing one of its vertices and
the five isolated vertices. More generally, whenever
a clique of six exists, the two outside vertices off
the clique cannot use its saturated labels. Each meets
at most three clique vertices through their distinct
unsaturated labels. Each therefore has at least three
nonneighbors in the clique, and we can pair them with
two different such vertices. This contradicts the
absence of two disjoint nonadjacent pairs. In a
six-clique case the resulting reservation lists for
the repeated pairs each forbid only the three labels
of one off-clique triple and at most one additional
label of positive core degree, since the two other
labels of its clique partner are saturated.

In fact a clique of six among the outside triples
can itself be absorbed as another core. The three
saturated labels \(a,b,c\) are new core labels, one
per layer. The six clique vertices comprise two
replacements of each coordinate of \((a,b,c)\),
and no triple outside the clique uses any of
those saturated labels. Thus the enlarged core
decomposition leaves exactly six fewer outside
vertices, with all earlier core adjacencies
preserved by the port model. In particular,
eight outside vertices containing a clique of
six reduce to the two-outside case and are
six-colorable. More generally one can repeatedly
absorb outside six-cliques until the outside
graph has none.

### A port-budget test for extending a repeated color

The extension lemma can also be used for some repeated
colors. For a missing color \(\alpha\) at a core \(u\),
let \(F\) be all its forbidden labels, let \(d\) count
the ports of \(u\) into \(F\), and let \(T_u\) count all
core ports into the labels of \(F\) **not** incident
to \(u\). If
\[
d\le3 \qquad \text{and} \qquad T_u<3(4-d),
\]
then the partial coloring can be extended at \(u\) by
the same rotation and exchange argument, even if
\(\alpha\) is used by several outside triples.

Use the earlier notation \(r\) for the number of reached
positions and \(f\) for their number in \(F\). If the
omission cannot be repaired, its \(r-f\) eligible
positions require at least \(3(r-f)\) distinct blockers.
The labels of \(F\) outside the neighborhood of \(u\)
contribute at most \(T_u\) blockers. Each forbidden
label incident to \(u\) but not reached contributes
at most two, since it already has a port of \(u\)
and an outside occurrence. Each reached forbidden
label contributes at most \(r-4\), because its palette
contains at least three of the \(r-1\) reachable colors.
The difference between the demanded and available
ports is at least
\[
\begin{aligned}
3(r-f)-\bigl(T_u+2(d-f)+(r-4)f\bigr)
&=3r-T_u-2d-(r-3)f\\
&\ge 3(4-d)-T_u+(r-4)(3-d)>0.
\end{aligned}
\]
Thus a repair exists. This also subsumes the
singly used color lemma, since for a single
outside triple \(T_u\le3(3-d)\).

If this test holds at every core for a repeated
color, that color can be left unreserved at the
start. Reserve the other repeated colors for
which the test fails, and extend using the
test and the singly used color lemma. Both
steps preserve coverage for colors already
reserved at every core. For example, a repeated
pair needs no initial reservation if its
forbidden labels have at most seven core ports
in total and at most two at any core:
\(T_u\le7-d<3(4-d)\). In the eight-outside case,
two selected repeated pairs can then be handled
by a Hall test for just the other pair.

### Bad pair reservations have maximum degree three in the diagonal model

Consider the model with one independent diagonal outside
triple per private label, so that each private layer-label
vertex has degree three in the port graph. Each core
port meets exactly one outside triple. Write \(a_i(u)\)
for the number of ports of core \(u\) meeting outside
vertex \(i\). These numbers are at most three, sum to
six at each core, and sum to nine over the cores
for each outside vertex.

For a proposed repeated pair \(i,j\), define its
excess at core \(u\) by
\[
e_{ij}(u)=\max(0,a_i(u)+a_j(u)-3).
\]
If this pair fails the single-color Hall test, some
core subset \(Q\) has only \(|Q|-1\) or fewer eligible
neighbors. Since the right degree is at most three,
the number of forbidden incidences in \(Q\) is at
least \(3|Q|+3\). Therefore
\(\sum_u e_{ij}(u)\ge3\).

For fixed \(i,u\), the contributions of all possible
partners satisfy
\[
\sum_{j\ne i} e_{ij}(u)\le a_i(u).
\]
For \(a_i(u)=0\) the sum is zero. For \(a_i(u)=1\)
only a partner with three ports contributes, and the
other five ports allow at most one such partner.
For \(a_i(u)=2\), the other four ports can contribute
at most two, by one partner with three ports or
two partners with two each. For \(a_i(u)=3\), the sum
just counts the other three ports. Summing over
cores gives a total partner excess at most nine.
Thus any outside vertex has at most three partners
with which it fails Hall. This bound is attained
in the cubic edge-gadget construction, where each
of its three neighbors gives a direct one-core
obstruction.

In particular, with eight diagonal outside triples,
the graph of pairs that pass the separate Hall
test has minimum degree at least four. It has two
disjoint edges, so in this model it is always possible
to choose the two repeated pairs so that each is
individually reservable. The remaining issue is
whether the reservations can be chosen edge-disjoint.
The small-port-budget test cannot settle this
submodel, since any pair forbids eighteen original
ports.

In fact the separately reservable pairs admit a perfect
matching on the eight outside vertices. Otherwise choose
two unmatched vertices of a maximum pairing. They have
no edge between them or to any other unmatched vertex.
At each matched pair their combined neighbor count is
at most two: any larger count gives them distinct
endpoints, allowing a two-edge replacement for the
matched pair. With at most three matched pairs, their
combined degree is therefore at most six, contradicting
the lower bound of eight. Thus all eight outside
vertices can be paired so that every pair passes Hall
on its own.
The degree bound did not depend on the outside set's
size. For any even number \(n\ge8\) in the same model,
the combined degree of two unmatched vertices would
be at least \(2(n-4)>n-2\), more than the maximum
matching can account for. So the separately reservable
pairs admit a perfect matching for all such \(n\).

### The eight-outside diagonal model is six-colorable

For the diagonal model, use the graph of outside pairs
whose total excess \(\sum_u e_{ij}(u)\) is at most two.
The degree proof above applied to this graph itself:
each vertex has at most three partners of excess at
least three. Choose two disjoint pairs \(A,B\) of
excess at most two.

At each core split its six ports into two sets of
three, one for each repeated color. To form the
set for \(A\), take ports forbidden to \(B\) first,
then ports forbidden to neither, and finally ports
forbidden to \(A\) if needed. The other three go to
\(B\). The forbidden sets are disjoint because these
outside triples are independent. If the original
counts forbidden to \(A,B\) are \(a,b\), the numbers
of forbidden ports in the resulting sets are
exactly \(\max(0,a-3)\) and \(\max(0,b-3)\),
respectively. In particular each set of three
ports per core loses at most two ports in total
when its own forbidden ports are removed.

Any set of \(q\) cores has at least \(3q-2\)
eligible incidences in either split graph. Since
its right degrees are at most three, it has at
least \(q\) neighbors. Hall gives a covering
matching in each split graph, and the matchings
are edge-disjoint by construction. Reserve the
two colors and extend the four singleton colors.
This proves the result for all eight-outside
diagonal instances, including the version with
different port pairs in the three layers.

On the displayed twelve-core instance where the
fixed two-side Hall partition fails, the split
uses pairs \(\{0,1\}\) and \(\{2,3\}\).
A checked full coloring, in the same port order,
is
`213504 | 523410 | 210453 | 235140 | 034125 | 324015 | 341520 | 502341 | 214530 | 023154 | 102354 | 102435`
with outside colors `00112345`. The construction
and extension algorithm also gave verified proper
colorings on 200 shuffled twelve-core completions.

### Splitting ports when some private labels have no outside occurrence

When the outside triples are independent but some
private labels do not occur outside, the same excess
bound still chooses two disjoint pairs of excess at
most two. The per-core counts used in its proof now
sum to at most six, which only helps. A label of port
degree four is neutral to both pairs. To use the
same Hall proof it suffices to split these four
ports between the two sets, with at least one in
each, while retaining the per-core excess limits.

This prescribed split can be checked by a bipartite
flow. First send each restricted port to the set
that permits it, up to three ports in that set, and
put any excess into the set that forbids it. Each core then needs a specified
number of its neutral ports for the first set.
For each neutral degree-four label impose lower and
upper bounds of one and three on its number of ports
in that set. Other neutral labels need no additional
bound. A feasible integral flow is exactly a split
with those assignments.

For example, feasibility is automatic if every
core has \(a,b\le2\). Assign each neutral port at a
core the fractional weight \((3-b)/(6-a-b)\) in
the first set. This meets the core's quota and lies
between one quarter and three quarters, so every
neutral degree-four label satisfies both bounds.
Integral flow then supplies a split, and the same
two Hall arguments finish the coloring.

### Exact cut test for the neutral-port split

After assigning the restricted ports for a fixed choice
of repeated pairs, let \(q_A(u),q_B(u)\) be the remaining
neutral quotas at core \(u\). For a set \(W\) of neutral
degree-four labels let \(e_u(W)\) count the ports from
\(u\) to \(W\). The neutral split exists exactly when
both inequalities
\[
|W|\le\sum_u\min\{q_A(u),e_u(W)\},\qquad
|W|\le\sum_u\min\{q_B(u),e_u(W)\}
\]
hold for every \(W\).

Indeed the bounded-flow cut conditions for a set of
labels require their total lower bound to be no larger
than what the cores can send there, and their total
upper bound to be no smaller than what the cores
must send there. These are sufficient by the circulation
cut theorem, using the core quotas as fixed supplies
and the neutral ports as unit arcs. Labels of degree at
most three have lower bound zero and upper bound their
degree. Including them cannot strengthen a lower cut.
It cannot strengthen an upper cut either: the mandatory
supply into a set can rise by at most the sum of the
degrees of the added labels. Thus only degree-four
labels are needed in the cuts. Their lower bound of
one gives the first inequality. Their upper bound of
three is equivalent to a lower bound of one for the
complementary quota, giving the second inequality.

The split can fail even with zero excess for both pairs.
Take eight independent diagonal outside triples
\(000,111,\ldots,777\), fourteen cores, and an unused
private label 8 in each layer. Use these port pairs.

| Layer | Pairs in core order |
| --- | --- |
| First | 84 85 86 87 02 57 70 63 13 05 61 24 14 23 |
| Second | 23 23 24 35 08 48 57 61 06 41 08 78 75 16 |
| Third | 24 35 23 23 17 67 54 78 61 18 80 58 06 04 |

For \(A=\{0,1\}\) and \(B=\{2,3\}\), the first four
cores each have three \(B\)-forbidden ports. Those occupy
all their slots in the set for \(A\), so all four ports
at the first-layer label 8 would join \(B\)'s set. The
first cut inequality fails on that single label. The
same instance can use \(\{0,3\}\) and \(\{1,2\}\) instead.
Both have at most two forbidden ports per core, so
the fractional split argument applies. The recorded
layer counts and pair exposures were checked directly.

### A split may leave a few neutral labels unsplit

The strict split is stronger than needed for the two
Hall tests. In either set, let \(E\) be the number of
ports discarded as forbidden and let \(B\) be the number
of neutral labels with all four ports in that set.
If \(E+B\le2\), the set has a covering matching.
Indeed \(q\) cores supply at least \(3q-E\) eligible
incidences. If they had at most \(q-1\) neighbors,
those neighbors could take at most \(3(q-1)+B\)
incidences, a contradiction. Both sets can use
this allowance independently.

For fixed pair choices and core quotas, a minimum-total
unsplit-label assignment is a min-cost flow. Each
neutral degree-four label has four unit-capacity arcs to
the sink with costs \(-1,0,0,1\). Adding one to the
cost of each such label makes a load of zero or four
cost one, and any intermediate load cost zero. Other
labels need only zero-cost arcs. As a result, if the
minimum total cost including those constants is at most
\(2-\max(E_A,E_B)\), it certifies both Hall tests.
The separate inequalities can also certify assignments
with larger total cost when the unsplit labels are
distributed between the sets.

For the fourteen-core example above, the original
pairs \(\{0,1\},\{2,3\}\) need no re-pairing when this
relaxation is used. A minimum assignment has one
unsplit label, with first-set loads \(0,2,2\) at the
three occurrences of label 8 in the separate layers.
The forbidden-port losses are both zero. The
resulting matchings, written as layer-label pairs
with layers numbered from zero, are
`22 12 23 13 18 14 25 16 03 05 06 17 15 02`
and
`08 25 06 07 10 05 15 28 01 00 20 18 04 11`.
Each covers all fourteen cores, avoids its own pair,
and is edge-disjoint from the other. The strict-flow
failure therefore records a limitation of that split
criterion for the same pair choice.

### The two relaxed cut bounds can be attained together

For fixed pairs and neutral quotas, define
\[
D_A=\max_W\left(|W|-\sum_u\min\{q_A(u),e_u(W)\}\right),
\]
where \(W\) ranges over neutral degree-four labels,
and define \(D_B\) using the other quota. Then the
minimum number of degree-four labels absent from
the first set is \(D_A\), and the corresponding minimum
for the second set is \(D_B\). Moreover a single split
attains both minima.

For the first minimum, match degree-four labels to
individual neutral ports, using at most \(q_A(u)\)
ports at a core. A capacitated matching cut gives
exactly \(D_A\) uncovered labels. Fill any remaining
core quotas with unused neutral ports at that core.
This preserves all labels already hit. The cut gives
the converse, and the second minimum is symmetric.

To see simultaneous attainment, choose a split
minimizing the number of degree-four labels with
first-set load zero, then minimizing the number with
first-set load four. Suppose another split has fewer
load-four labels. The difference of the first-set
assignments decomposes into alternating paths and
cycles: at each core pair the outgoing and incoming
ports, and at each right label cancel equal numbers
where possible. Each path transfers one unit from a
label whose load must fall to a label whose load must
rise, without changing any core quota.

There are more labels that lose load-four status
than labels that gain it. Each lost label supplies
at least one such path. A path from one of them
can create a new load-four label only by ending at a
degree-four label with current load three. Each of
those endpoints can receive just one unit and then
has load four in the comparison split. Therefore
some path from a lost label ends at an endpoint
where it creates no new load-four label. Use just
that path. Its source drops from four to three, so
no new label becomes empty. This improves the
secondary objective, proving simultaneous attainment.

Consequently the relaxed split certificate is exact
for these fixed assignments and quotas: it is
feasible precisely if
\(E_A+D_B\le2\) and \(E_B+D_A\le2\).
The indices cross because a label absent from one
set is unsplit in the other. Exhaustive assignment
checks on 500 small neutral incidence graphs agreed
with both cut bounds and their simultaneous attainment.

### The relaxed split test reduces to a graph of pairs

For a fixed outside pair \(P\), write \(t_P(u)\) for
its forbidden port count at core \(u\) and
\(E(P)=\sum_u(t_P(u)-3)^+\). Let \(D(P)\) be the
deficiency of the capacitated matching from neutral
degree-four labels to cores with quota
\((3-t_P(u))^+\). These labels have no outside
occurrences, so their identities and incidences
do not depend on which pairs are chosen.

For two disjoint pairs \(A,B\), let \(a=t_A(u)\),
\(b=t_B(u)\), and \(n=6-a-b\). In the prescribed
split the first set has neutral quota
\(q_A(u)=\min\{n,(3-b)^+\}\). The ports forbidden
to \(B\) take up to three slots in the first set;
if there are not enough neutral ports to fill the
other slots, it takes precisely the unavoidable
excess from the ports forbidden to \(A\). For a
degree-four label subset \(W\), \(e_u(W)\le n\), so
\[
\min\{q_A(u),e_u(W)\}
=\min\{(3-b)^+,e_u(W)\}.
\]
Thus \(D_A=D(B)\), independent of the other pair
\(A\), and \(D_B=D(A)\). The two relaxed Hall budgets
are exactly \(E(A)+D(A)\le2\) and
\(E(B)+D(B)\le2\). The search therefore needs
only one capacitated matching per candidate pair.
The eight-outside case passes this certificate
precisely when the graph of pairs of score
\(E(P)+D(P)\le2\) contains two disjoint edges.

In a finite screen, we independently shuffled the
regular port slots in each layer, rejecting a layer
pairing if a core received a repeated label. For
each of 1, 2, 4, 8 and 16 unused private labels
per layer, 200 instances with eight independent
diagonal outside triples were checked. Every
instance had two disjoint pairs of score zero,
so even the strict split sufficed for some pair
choice throughout this screen.

### Re-pairing does not always give a strict neutral split

The score-zero conclusion of the shuffled screen fails
in a regular completion. Use the same eight diagonal
outside triples and unused label 8 as in the earlier
fourteen-core example, with these port pairs.

| Layer | Pairs in core order |
| --- | --- |
| First | 85 34 37 78 07 20 81 24 63 16 06 18 25 54 |
| Second | 51 31 74 82 03 82 51 47 73 46 08 80 62 65 |
| Third | 50 32 27 86 04 10 14 48 35 76 86 81 32 57 |

The only score-zero pairs are \(\{0,1\}\),
\(\{1,2\}\), and \(\{1,7\}\). Because all three
contain vertex 1, no two disjoint pairs meet the
zero-excess, fully split certificate. Allowing
one unit of loss per set suffices: for example,
\(\{0,1\}\) and \(\{2,4\}\) have scores zero and one.
The three neutral degree-four labels make this
calculation small. For each of the 28 pairs,
compute its core exposures and test all eight
subsets of neutral labels in the cut formula for
\(D(P)\). In lexicographic pair order the scores
are
`0 1 1 1 1 1 1 | 0 1 1 2 1 0 | 2 1 1 1 1 | 1 1 1 2 | 1 1 2 | 1 1 | 1`.
The example therefore distinguishes the strict
certificate from its relaxed form even after
the outside pairs can be chosen freely.

### Universal bounds on the neutral quota deficiency

Take a set of independent outside triples with the
usual degree-four completion, and let \(t(u)\) be
the number of ports of a core into a proposed
repeated class. Write \(D\) for the neutral cut
deficiency with quota \((3-t(u))^+\). For a set
\(W\) of neutral degree-four labels put
\(e=e_u(W)\) at each core. Its contribution to the
cut deficiency is \(e/4-\min((3-t(u))^+,e)\),
since every label in \(W\) has four ports. At a core
with positive quota this contribution is nonpositive,
using \(e\le6-t(u)\). Only cores with \(t(u)\ge3\)
can contribute positively, by at most three quarters.

For one outside triple the deficiency is always zero.
If there is at most one core of quota zero, the above
bound gives a deficiency less than one. If there are
two, at most three incidences into the outside triple
remain at all other cores. In particular at most one
other core has \(t(u)=2\). Any set of labels \(W\)
must meet a core with \(t(u)\le1\), because each
degree-four label has four distinct core neighbors.
Such a core, when it meets \(W\), gives slack at
least three quarters in the count: for \(t(u)=1\)
use \(1\le e\le5\) and quota two, and for
\(t(u)=0\) use \(1\le e\le6\) and quota three.
This offsets one of the two zero-quota contributions,
again leaving deficiency less than one.

If three cores have quota zero, they use all nine
incidences into the outside triple and all the other
cores have quota three. With \(w=|W|\), at least
\(\max(w,4w-9)\) incidences meet other cores, since
each label has at least one such neighbor and the
three zero-quota cores offer at most nine ports.
For \(w\le3\) the available quotas cover at least
\(w\) in the cut: any core with at least three
incidences already supplies three, and otherwise
no positive quota truncates the count.
For \(w\ge4\), the available quotas cover at least
half of \(4w-9\), rounding up, which is at least
\(w\). This proves the claimed zero deficiency.

For an independent pair the neutral deficiency is
at most three. With at most five zero-quota cores,
their contributions total at most \(15/4\), hence
the integer deficiency is at most three. If there
are six such cores, they consume all eighteen
forbidden incidences. In each layer they consume
six forbidden ports and therefore have at most
six neutral ports there. All other cores have quota
three. For a set of four degree-four labels, the
six zero-quota cores can meet at most fourteen
of its sixteen ports: distributing four labels over
three layers gives a maximum of \(6+4+4\).
Thus at least one unit of quota is supplied and the
deficiency is at most three. For five labels,
the analogous maximum is \(6+6+4\), leaving
at least four ports of which the quotas supply
at least two. For \(w\ge6\), the zeros contribute
at most eighteen ports, and the other quotas
supply at least half of \(4w-18\), giving deficiency
at most \(9-w\le3\). Smaller sets of at most three
labels have deficiency at most three directly.

The pair bound is sharp even at zero excess.
Use eight diagonal outside triples and unused
label 8, and in each of the three layers take
the same fourteen core port pairs
`80 80 80 81 12 13 25 25 36 36 46 47 47 57`.
The pair \(\{0,1\}\) has exposure three on its
first six cores and zero elsewhere. All three
neutral degree-four labels meet only those
zero-quota cores, giving \(D=3\) and \(E=0\).
Thus the relaxed two-unit certificate cannot
hold for every choice of repeated pair.

### A failed relaxed pair test has a bounded local certificate

For a fixed independent pair let \(t(u)\) be its
forbidden exposure and \(E=\sum_u(t(u)-3)^+\).
For a neutral cut \(W\), write \(e=e_u(W)\).
The local bound
\[
2\min((3-t(u))^+,e)
\ge e-t(u)+2(t(u)-3)^+
\]
follows from \(0\le e\le6-t(u)\). For
\(t(u)\le3\), if the minimum is \(e\) the
bound is immediate, and otherwise it reduces
to \(e\le6-t(u)\). For \(t(u)>3\) the
right side is \(e+t(u)-6\le0\).

Let \(d(W)\) be the quota deficiency of the
cut. Sum only over cores meeting \(W\);
their neutral incidences total \(4|W|\).
The nonnegative charges
\(t(u)-2(t(u)-3)^+\) total \(18-2E\)
over all cores. Hence
\[
d(W)\le 9-E-|W|.
\]
If \(E\le2\) and the score test fails, take
an inclusion-minimal cut of deficiency at
least \(3-E\). It has at most six labels.

There is also a localization bound independent
of the number of unused private labels. Each
connected component of that cut, in the incidence
graph of its labels and their neighboring cores,
has positive deficiency. Components with
nonpositive deficiency could be dropped
without hurting the certificate. Every positive
component meets a core with nonzero forbidden
exposure, since with zero exposure throughout
the same count gives deficiency at most minus
its number of labels. It follows that every
label of the certificate is at distance at most
eleven in the neutral incidence graph from
one of the at most eighteen exposed cores.
Thus an arbitrarily large neutral portion of
a completion can be discarded when searching
for a failing certificate for a given pair.

### A common bound on the neutral labels needed for all pairs

A minimal certificate for a pair of excess \(E\le2\)
contains at most one core of zero forbidden exposure
among its neighbors. To see this, choose a minimal
set \(W\) of neutral labels with deficiency at least
\(3-E\). At any core meeting \(W\), its incidence
count \(e_u(W)\) exceeds its quota. Otherwise removing
one of its incident labels from \(W\) loses at least
one unit of supply and therefore does not decrease
deficiency, contradicting minimality. At a core with
zero exposure, this means \(e_u(W)\ge4\), and its
contribution to deficiency is at most
\(6/4-3=-3/2\).

The positive contributions are all from cores with
zero quota. Such a core has exposure \(t\ge3\) and
contributes at most \((6-t)/4\). Their total is
at most \((18-2E)/4\) by the earlier charge bound.
Two cores with zero exposure would therefore leave
deficiency at most \((18-2E)/4-3<3-E\) for
\(E\in\{0,1,2\}\). This is impossible.

Each label in a minimal certificate consequently
has at least three neighbors among the pair's
exposed cores. For one pair, those cores have at
most \(6\cdot18-18=90\) other ports in total, so
at most thirty neutral labels can occur in any
certificate. With eight independent outside
triples, the union of all their exposed cores has
at most \(6\cdot72-72=360\) other ports. Every
certificate for every pair uses only labels with
at least three neighbors in this union. There are
at most 120 such labels, irrespective of how
many unused private labels the instance has.
Thus all twenty-eight relaxed scores can be
tested against the same bounded label set, for
the purpose of deciding whether each is at most
two. Pairs with larger excess already fail.

The six-label certificate bound is sharp. In the
eight-outside diagonal model add unused private
labels 8 and 9 and take these sixteen port pairs
in each layer:
`80 80 80 91 91 91 89 25 25 25 36 36 36 47 47 47`.
For the pair \(\{0,1\}\), the first six cores
have exposure three and the seventh has exposure
zero. All six neutral degree-four labels have
their three other neighbors among the first
six cores and their only positive-quota neighbor
at the seventh. That core has quota three, so a
neutral subset has deficiency
\(\max(0,|W|-3)\). Excess is zero, and only the
full six-label set certifies failure of the
two-unit bound. This also realizes a certificate
with one zero-exposure core.

### A core-set formula for the relaxed pair score

For any core set \(Q\), let \(c(Q)\) be the number of
neutral degree-four labels whose four incident cores
all lie in \(Q\). For a proposed pair \(P\) let
\(t_P(Q)=\sum_{u\in Q}t_P(u)\). Its relaxed score
has the equivalent formula
\[
E(P)+D(P)=\max_Q \bigl(t_P(Q)-3|Q|+c(Q)\bigr).
\]
In particular, the same core-set function \(c\)
serves all of the pair choices.

To prove the formula, add the excess to the earlier
label-set maximum for \(D(P)\). At each core use
\[
(t-3)^+-\min((3-t)^+,e)=\max(t-3,-e).
\]
Choose \(Q\) to record the cores taking the first
term of this maximum. The resulting objective over
\(Q,W\) is
\[
t_P(Q)-3|Q|+|W|-\sum_{u\notin Q}e_u(W).
\]
For fixed \(Q\), each neutral label contributes
one if it has no neighbor outside \(Q\), zero if
it has one, and a negative amount otherwise.
Maximizing over \(W\) therefore gives exactly
\(c(Q)\) as the last term.

This gives a second small failure certificate.
Every completely internal neutral label uses
four ports that are outside the pair's forbidden
set, so \(4c(Q)\le6|Q|-t_P(Q)\). A score
of at least three consequently implies
\(t_P(Q)\ge2|Q|+4\). Since an independent
pair has just eighteen forbidden incidences
in all, a witness uses at most seven cores.
One can also take a minimal witness. Each of
its cores then satisfies \(t_P(u)+h_Q(u)\ge4\),
where \(h_Q(u)\) counts its incident completely
internal neutral labels: deleting that core
would otherwise leave the score at least as
large. The core and label formulas agreed
in exhaustive checks of 300 small incidence
instances.

### A density bound gives two usable pairs at low concentration

Consider eight independent outside triples. Count a
neutral degree-four port toward \(H\) if its core has
three ports incident to one of the outside triples.
Then \(H\le24\) suffices for six-colorability. In
particular, the two-pair certificate works if no
core has three ports incident to the same outside
triple, even with arbitrarily many unused labels.

If the graph of pairs of score at most two has no
two disjoint edges, its edges form a star or triangle.
In either case there is a set \(X\) of six outside
vertices all of whose pairs have score at least
three. Their fifteen pair scores sum to at least
45.

At a core, write \(s\) for its total exposure to \(X\)
and \(n\) for its number of ports to neutral
degree-four labels. We have \(s+n\le6\). For a
pair of exposure \(t\) here, charge
\((t-3)^+\) toward its excess and at most \(n/4\)
toward its neutral deficiency when \(t\ge3\).
This bounds the total score from above because
all other cores have nonpositive contributions
to any quota cut.

When all exposures to individual vertices of
\(X\) are at most two, let \(x,y\) count those
having exposure two and one. The total charge
at the core is at most
\[
\binom{x}{2}+\frac{n}{4}
\left(\binom{x}{2}+xy\right)\le s/2.
\]
For \(x=0\) this is zero. For \(x=1\), use
\(n\le4-y\) and \(y(4-y)/4\le1\). For
\(x=2\), use \(0\le y\le2\) and
\((2-y)(1+2y)/4\le3/4\). For \(x=3\),
\(s=6\) and \(n=0\).

If some vertex of \(X\) has exposure three
and \(n>0\), it is the only such vertex, and
all other exposures total at most two. The
pair excess contributions sum to \(s-3\).
At most five pairs contribute to neutral
deficiency, namely the pairs containing the
vertex of exposure three. The aggregate
charge is at most \(s-3+5n/4\le s/2+3n/4\).
With \(n=0\) the earlier excess bound by
\(s/2\) applies directly. Summing over cores
gives at most \(27+3H/4\). This is already
less than 45 for \(H<24\).

At \(H=24\), equality would require every
term in the bound to be attained. Choose one
neutral label at a core of exposure three to
some \(i\in X\); such a core exists because
the neutral charge is positive in equality.
For every one of the five pairs containing
\(i\), the label must be in a maximizing cut
to collect its quarter unit at that core.
Furthermore no other core can give negative
slack in any of these cuts. Therefore each
of the label's three other neighbors must
have pair exposure at least two for all five
pairs: exposure zero or one at a core with
a cut incidence gives strictly negative slack.
A neighbor cannot achieve this with exposure
zero or one to \(i\) itself, since it would need
at least one incidence from each of the five
other vertices and also has the neutral port.
Thus each neighbor has exposure at least two
to \(i\). These three neighbors and the
original core exhaust the nine ports into
\(i\), with counts \(2,2,2,3\).

At each of the three neighbors, at least one of
the other five vertices is absent. Its pair
with \(i\) has exposure two there. To avoid
negative slack in that pair's cut, this
neighbor must have four neutral incidences
in the cut, since its quota is one. It
therefore has exactly two exposed ports, both
to \(i\), and four neutral ports. Its actual
local charge over the fifteen pairs is zero,
strictly below its local bound \(s/2=1\).
This contradicts equality. Hence the graph
of usable pairs has two disjoint edges also
at \(H=24\), finishing the result.

### The all-or-three exposure model is six-colorable

Suppose there are eight independent outside triples
and every core meets each outside triple in either
zero or three ports. This includes both cores whose
ports all meet two outside vertices and cores whose
other three ports go to unused labels. Arbitrarily
many cores with no outside exposure are allowed.

As before it suffices to rule out six outside vertices
\(X\) whose fifteen pair scores are all at least three.
Call a core with exactly one outside neighbor a
single-neighbor core, and one with no outside neighbor
a pure core. For a fixed pair \(P\), the cores with
neutral ports are either pure or single-neighbor.
In the neutral deficiency bound, a pure core of cut
degree \(e\) contributes at most \(-e/4\), since
\(\min(3,e)\ge e/2\). A single-neighbor core supplies
a charge of one quarter per cut incidence if its
outside neighbor belongs to \(P\) and minus three
quarters otherwise. Its quota is zero in the first case and three
in the second.

If a neutral label has \(h\) single-neighbor cores,
of which \(z\) belong to the pair's two outside
vertices, its charge is at most \(z-h/2-1\).
This is positive only if all three or four of its
single-neighbor cores belong to the chosen pair.
The positive charge is one half for \(h=3\) and
one for \(h=4\).

Let \(H_X\) count the neutral ports of single-neighbor
cores belonging to \(X\). Let \(M_X\) count labels
with three such neighbors all belonging to the
same vertex of \(X\), and one pure neighbor.
Each of these labels can charge one half to
five pairs. Every other positively charged label
requires two distinct outside vertices, so it
can charge just one pair, and at most one quarter
per participating neutral port. A label cannot
have four neighbors belonging to only one outside
vertex because that would require twelve
incidences to it. Thus the sum of neutral
deficiencies is at most
\[
\frac{H_X-3M_X}{4}+\frac52 M_X.
\]

Let \(C_X\) count cores with two outside neighbors
both in \(X\). Each of these contributes three
units of excess to exactly one pair, and none of
the other cores contributes excess. Also
\(H_X+6C_X\le54\), since these counts use distinct
incidences to the six vertices in \(X\). The
total pair score is therefore at most
\[
3C_X+\frac{H_X-3M_X}{4}+\frac52 M_X
\le 27-\frac{H_X}{4}+\frac74 M_X
\le 27+M_X\le45.
\]
Here \(H_X\ge3M_X\), and each outside vertex
can account for at most three of the labels in
\(M_X\).

Equality would require \(M_X=18\) and \(H_X=54\).
Thus every neutral port of a single-neighbor
core belonging to \(X\) is at one of the
three labels counted in \(M_X\) for that outside
vertex. Take one such label belonging to
\(i\in X\), and let \(u\) be its pure neighbor.
For each pair \(\{i,j\}\) in \(X\), equality
requires including this label in a maximum
deficiency cut to collect its positive charge.
Equality at \(u\) requires all six of its
ports to meet that cut, since
\(\min(3,e)> e/2\) for \(1\le e\le5\).
Any label without a neighbor belonging to
\(i\) or \(j\) has strictly negative charge
and cannot be in an equality cut. Therefore
all six labels at \(u\) must be among the
three labels of \(i\) and the three of \(j\).
Doing this for two different \(j\) forces all
six to be among the three of \(i\), impossible.
The score sum is strictly less than 45, so
two disjoint pairs pass the relaxed test and
the extension lemma completes the coloring.

### The eight-independent-outside case is six-colorable

The relaxed pair certificate always works for eight
independent outside triples, including completions
with unused private labels and arbitrary port
concentrations. The following proof uses a finite
local inequality checked by
`check-independent-pair-charges.cpp`.

As above, if no two disjoint pairs have score at
most two, some six-element set \(X\) of outside
vertices has all fifteen pair scores at least
three. Fix \(X\). At a core write \(a_i\) for
its exposure to \(i\in X\), let \(s=\sum_{i\in X}a_i\),
and let \(n\) be its number of ports to neutral
degree-four labels. Set
\[
E_u=\sum_{\{i,j\}\subset X}(a_i+a_j-3)^+.
\]
The total excess of the fifteen pairs is
\(\sum_u E_u\). The earlier pair-excess inequality
gives \(E_u\le s/2\).

For \(n>0\), a neutral incidence at this core
has charge
\[
w_{ij}=\frac14-\min\left(1,\frac{(3-a_i-a_j)^+}{n}\right)
\]
for pair \(\{i,j\}\). This is an upper bound per
port on the contribution to any neutral cut,
since \(e\le n\) implies
\(\min(c,e)\ge e\min(1,c/n)\).
Thus, summing over neutral labels, the pair's
deficiency is at most the sum of the positive
parts of the four-neighbor charges. At this
core give each neutral port allowance
\[
b=\frac{5s/6-E_u}{n}.
\]
The total allowance plus excess is \(5s/6\)
at such cores. At cores with \(n=0\), excess
alone is at most \(s/2\).

The local inequality is that the sum of the fifteen
positive-part charges at a neutral label is at
most the sum of its four allowances. Here is the
finite check and the reductions that make it
exhaustive.

- For a core with all \(a_i\le2\), use the proxy
  \(n=6-s\). Increasing \(n\) can only increase
  charges and decrease the allowance. The proxy
  is determined by the six entries in
  \(\{0,1,2\}\) with sum at most five.
- If a core has some \(a_i=3\), then its charges
  are one quarter for pairs containing \(i\) and
  minus three quarters for all other pairs.
  Indeed, for a pair not containing \(i\),
  its exposure is at most \(s-3\) and its quota
  is at least \(6-s\ge n\). Also \(E_u=s-3\),
  so \(b\ge5/6\). Use the proxy with exposure
  three to \(i\) alone and \(n=3\), which has
  exactly this allowance.
- When all four neighbors use the first type,
  the earlier light-core bound \(E_u+n
  \sum_P\max(0,w_P)\le s/2\) proves the
  inequality, strictly if any of their \(s\)
  are positive. Otherwise enumerate tuples with
  one to four neighbors of the second type.
  Relabel the six outside vertices so the
  first such neighbor uses vertex zero. Order
  neighbors within each type, and reject
  tuples where any outside vertex has more
  than nine incidences at the four cores.
  The proxies never increase that incidence
  count. All arithmetic uses integer units of
  \(1/360\), an exact common denominator for
  both charges and allowances.

The checker examined 4,278,680, 258,864, 6,027 and
55 accepted profiles with one through four
concentrated neighbors, respectively. Their
maximum charge minus allowance in units of
\(1/360\) was \(-300,-180,0,-840\). Equality
with a concentrated neighbor occurs only for
three concentrated cores attached to the same
outside vertex and a fourth core of exposure
zero. In equality, the original concentrated
cores each have \(s=n=3\). The fourth core has
\(n=6\), because a smaller value gives strictly
more negative charge for every pair containing
that outside vertex. It is therefore a pure core.

Summing the local inequalities gives a total
score ceiling of \(5\sum_u s/6=45\), since
each of the six outside triples has nine core
ports. If equality holds, no core of positive
exposure can have \(n=0\), and every neutral
label with positive exposure among its neighbors
has the equality profile just described. Thus
all neutral ports of every core exposed to
\(X\) reach labels with three concentrated
neighbors belonging to the same outside
vertex and a pure fourth neighbor. For each
outside vertex there can be at most three
such labels.

Take one such label belonging to \(i\in X\) and
its pure neighbor \(u\). For each pair
\(\{i,j\}\) with \(j\in X\setminus\{i\}\),
equality forces a maximizing cut to include
that label, which has positive charge. At
\(u\), equality in the per-port bound
requires all six ports in the cut because
\(\min(3,e)> e/2\) for \(1\le e\le5\).
Any neutral label without a neighbor belonging
to \(i\) or \(j\) has strictly negative charge
and cannot belong to that cut. So all six
labels at \(u\) must belong to \(i\) or \(j\).
Doing this for two different \(j\) forces all
six to belong to \(i\), which has at most
three. This rules out equality and hence
the bad six-vertex clique. Two disjoint
pairs pass the relaxed certificate, giving
the asserted six-coloring.

### A split flow for intersecting outside triples

The relaxed split certificate also has a flow test when
the forbidden labels of the two proposed repeated pairs
intersect. The pairs themselves must be disjoint independent
pairs of outside vertices. Split the six ports at each core
into two sets of three. A set's loss is its number of ports
forbidden to that color, plus the number of degree-four
labels wholly assigned to it. A loss at most two in each
set gives the two covering matchings by the same Hall
count as before. This remains a sufficient coloring
criterion rather than a necessary one.

Send three units from each core through unit arcs for its
ports to their labels. A unit chooses membership in the
first set. Let \(S\) be the number of ports forbidden to
both colors, and try each integer \(m\) from
\(\max(0,S-2)\) to \(\min(2,S)\). This is the number of
those ports put in the first set, leaving \(S-m\) in the
second. The range is empty if \(S>4\).

Use three collecting vertices beyond the label vertices:

- A shared-port collector takes all flow from labels
  forbidden to both, with an exact outgoing total \(m\).
- A first-loss collector takes all flow from labels
  forbidden only to the first color. Its outgoing
  capacity is \(2-m\).
- A second-saving collector takes all flow from labels
  forbidden only to the second color. Its outgoing
  lower bound is \(B+N+S-m-2\), where \(B\) is the
  port count at those second-only labels and \(N\)
  is the number of degree-four labels.

Here a unit sent from a second-only label removes one
forbidden port from the second set. At each degree-four
label, allow four unit-capacity outgoing arcs: one to
the second-saving collector, two directly to the sink,
and one to the first-loss collector. A first unit
prevents an unsplit label in the second set, and a
fourth creates one in the first set. Degree-four
labels are forbidden to neither color, since any
outside occurrence would reduce their port degree.
Other labels with neither restriction go directly
to the sink. A negative lower bound can be replaced
by zero.

The four parallel choices can be normalized to use
the second-saving arc first and the first-loss arc
last without hurting either bound. With that
normalization their contributions are precisely the
two unsplit-label losses. Thus the collecting bounds
give the desired two budgets. Conversely any split
within the budgets yields such a flow by using
normalized arcs and its own shared-port count \(m\).
Integral capacities and supplies give an integral
split whenever the flow is feasible.

The flow test agreed with exhaustive splits for
820 candidate pairings on small regular completions,
including 816 with active ports forbidden to both
colors. In a separate screen, all 400 sampled
completions with intersecting outside triples found
a certified pairing. The sample used 80 completions
each on 3, 4, 5, 8 and 12 private labels per layer.
These checks leave open whether the flow test always
finds a pairing.

#### The shared-port bound always has a candidate

For eight distinct outside triples of maximum label multiplicity four,
there are two disjoint independent pairs with at most four ports
forbidden to both repeated colors. This is a finite enumeration of the
outside triples alone. A label appearing twice in the four chosen
triples appears once in each pair, since each pair is independent. A label
cannot appear more than twice among those four. A label of total outside
multiplicity \(d\) leaves \(4-d\) core ports. The cost of the pairing is
therefore the sum of \(4-d\) over the labels repeated among its four
vertices, and depends on the four vertices alone.

The [enumerator](check-shared-forbidden-ports.cpp) represents each
coordinate by a partition of the eight vertices into equal-label blocks
of size at most four. The size signatures can be ordered by permuting
coordinates, and a vertex permutation fixes a representative of the
first signature. The stabilizer of that partition is generated by swaps
within each block and swaps of entire equal-size blocks. The enumerator
takes one orbit representative for the second coordinate under these
generators and tries every third partition of admissible signature. A
pair of vertices together in all three partitions would give a repeated
triple, so those configurations are excluded. The candidate pairs are
the vertex pairs that share no block in any of the three coordinates.

The check generated 3,795 partitions and examined 1,164,103
configurations after these reductions. The counts by minimum shared
cost were 772,574 at zero, 343,176 at one, 46,245 at two, 2,080 at
three, and 28 at four. The bound guarantees that the allowed interval
for the shared-port allocation \(m\) is nonempty for at least one pair
choice. The core incidence can still constrain the two loss collectors.
The remaining question is whether some candidate admits the full flow.

#### Splitting one port per coordinate can fail

Take the eight outside triples, in order, to be
`000, 011, 101, 110, 222, 233, 323, 332`. In each coordinate,
give the four cores, in order, port pairs `02, 03, 12, 13`.
Each of the four labels in each coordinate occurs twice outside
and at two cores, as required.

The first four triples and the last four triples each form a
clique, and there are no edges between them. Each independent pair
uses one triple from each clique. Between the two selected triples
in either clique there is exactly one coordinate of agreement.
Thus the two independent pairs always have exactly four shared
forbidden ports, two from each agreement. The loss budgets must
be spent entirely on these ports, so every label forbidden to
only one color must put all its ports on the other side.

There is at least one coordinate where neither clique's selected
triples agree. In that coordinate the first repeated color is
forbidden one label from each clique, and both are exclusive to
it. These two labels meet at a core because the port pairs in that
coordinate form the complete bipartite graph between the two
label sets. The split must put both ports on the second side.
This rules out a split taking exactly one port per coordinate
on each side at every core, for every pair choice.

The full split succeeds for pairs `(011,233)` and `(101,323)`.
Using one-based coordinate numbers, the first side takes the
following coordinate-label pairs at the four cores:

| Core | First side |
| --- | --- |
| 1 | `(2,0), (2,2), (3,2)` |
| 2 | `(1,3), (2,0), (3,3)` |
| 3 | `(1,1), (2,2), (3,2)` |
| 4 | `(1,1), (1,3), (3,3)` |

The second side takes the complement. The first side loses the
two ports of label 3 in coordinate 3, and the second side loses
the two ports of label 1 in coordinate 3. Every port label has
degree two, so neither side has unsplit degree-four losses.
This example requires allowing the split to transfer capacity
across coordinates at a core.

In a separate randomized screen of the 28 outside configurations
with minimum shared cost four, the full flow found a pair choice
for all 5,845 sampled completions. For each configuration, 35
completions were generated at each admissible label count from
four to nine per coordinate. This covers the sampled incidences;
the arbitrary-incidence question remains open.

#### Small cut witnesses when the shared cost is four

For a fixed pair choice of shared cost four, put the ports of
first-only labels on the second side and the ports of second-only
labels on the first. Merge all shared labels into one residual
vertex with four incident ports, retaining parallel incidences.
The residual constraints on the first side are:

- At a core with \(a\) ports already assigned to the second side
  and \(b\) to the first, take exactly \(3-b\) residual ports.
  Reject immediately if either \(a\) or \(b\) exceeds three.
- At an unmarked degree-four label, take between one and three
  ports. At the shared vertex, take exactly two.
- Other labels impose no quota.

There is an exact cut test using only subsets of the constrained
vertices (the unmarked degree-four labels and the shared vertex).
For either side, take any such subset \(X\). Its demand is
\(|X|\) plus one if it includes the shared vertex. Write \(k_u\)
for the number of residual ports from core \(u\) into \(X\), and
\(r_u\) for the residual quota of that side at that core. The cut
condition is that the demand is at most \(\sum_u\min(r_u,k_u)\).
To see sufficiency, use a flow from cores to residual vertices,
with exact core supplies \(r_u\) and an interval on each label
output. A cut with a label subset \(X\) on the demand side gives
the stated lower-quota inequality. Cuts for upper quotas give
the same inequality for the complementary assignment, since its
lower quota at a label is the degree minus the upper quota.
Equivalently, for a lower-quota cut, each core can contribute
at most its supply or its number of unit arcs into \(X\),
whichever is smaller. An unconstrained vertex contributes no
lower demand on either side, so deleting it from \(X\) can only
make the test harder.

The subset size that needs testing is bounded independently of
the number of cores. On the first side, let
\(D=\sum_u\max(0,b_u-a_u)\). Since \(k_u\le 6-a_u-b_u\),
\[
2\min(3-b_u,k_u)\ \ge\ k_u-\max(0,b_u-a_u).
\]
Every constrained vertex has exactly four residual ports, so
the cut capacity is at least \(2|X|-D/2\). The cut is automatic
if \(|X|\ge D/2\) without the shared vertex, and if
\(|X|\ge 1+D/2\) with it. For the second side exchange \(a\)
and \(b\). Each color uses six labels and shares at least two
of them, because a shared label contributes at most two ports
and the shared cost is four. Thus each side has at most twelve
forced ports and \(D\le12\). It suffices to check sets of size
at most five without the shared vertex, or at most six with it.
This localizes failure of a fixed pair choice; choosing a pair
for which all the cuts pass remains open.

The test can be restricted further. Join two constrained vertices
when they have residual ports at a common core. The cut demand
and capacity add over the connected components of a chosen set,
so a violation has a connected witness. It must touch a core
with positive imbalance for the side being tested. Otherwise
the same estimate gives twice the subset size, enough even
with the extra shared demand. There are at most twelve such
cores per side, and the graph on constrained vertices has
maximum degree at most twenty. Consequently, for a fixed pair
choice, all potential cut witnesses can be found by growing
connected sets of at most six vertices from the constrained
neighbors of those cores. The radius is bounded even when the
unmarked incidence graph is arbitrarily large.

One neighborhood works for all cost-four pair choices of a fixed
outside pattern. Start at every core touching a label that occurs
outside, and explore through degree-four labels and cores. There
are at most 72 root cores, since each coordinate has at most
\(4\cdot8-8=24\) ports at its outside labels. Any walk through
the merged shared vertex can instead restart at a root core,
since all its ports belong to outside labels. Therefore the
connected witnesses above can be read from six rounds of adding
incident degree-four labels and all their incident cores,
together with the root cores' complete outside-label incidences.
Core quotas use just the forced counts, which are already
determined at the roots and vanish at all other cores. This
gives a common bounded neighborhood for the simultaneous pair
test on the 28 patterns of minimum shared cost four.

On 11,960 cost-four pair choices from sampled regular completions
of the 28 patterns, the bounded cut test agreed with the original
flow in every case. The flow accepted 11,822 choices and rejected
138.

#### A bounded neighborhood for every candidate pair choice

The same localization applies with shared cost \(S\le4\), by
enumerating where the unused loss budget is spent. Fix the
first-side shared quota \(m\), with \(m\le2\) and \(S-m\le2\).
For each side designate a set of exclusive forbidden ports
that are allowed to go to that side. Place those precisely
on that side and force all other exclusive ports to their
preferred sides. Charge one unit per designated port.
Also designate a set of unmarked degree-four labels whose
split constraint may be dropped, charging one unit each.
There are at most \(4-S\) designations in total. Each designated label is charged to the side where it may be
unsplit. If
designated for the first side, its first-side interval is
\([1,4]\); if designated for the second, it is \([0,3]\).
The unchanged endpoint rules out an uncharged unsplit label
on the other side. There is no need to designate a label twice.
Every feasible split determines designations from its actual
losses, and a feasible assignment for the selected intervals
spends at most the allocated budgets.

After these choices the same two lower-quota cut tests apply.
Each side tests a collection of unmarked degree-four labels
with lower demand one, and possibly the merged shared vertex
with demand \(q\), where \(q=m\) or \(q=S-m\). A zero-demand
vertex can be left out. Let \(t\) be the number of unmarked
labels in the collection, and \(s\) indicate whether it contains
the shared vertex. The cut capacity bound is
\[
  \sum_u\min(r_u,k_u)\ \ge\ 2t+sS/2-D/2,
\]
against demand \(t+sq\). Let \(h\) be the number of shared
labels, including those with no ports. On a given side there
are at most \(3(6-h)\) nominal forced ports because there
are at most \(6-h\) exclusive labels for the other color.
At most \(2-q\) designated ports can move onto that side.
Hence \(D\le3(6-h)+2-q\le20\). Without the shared vertex,
a failing cut has \(t<D/2\le10\). With the shared vertex,
\(h\ge1\) and \(q\le S\), so a failure requires
\[
  t<D/2+q-S/2\le 10-3h/2+(q-S)/2\le 8.5.
\]
There are at most nine vertices in either case.

As before, capacity and demand add over connected components.
A connected witness missing the shared vertex must meet an
imbalanced core, since otherwise its capacity is at least
twice its demand. A witness containing the shared vertex
already meets a root when \(S>0\). All forced assignments,
including designated exclusive ports, occur at the roots.
Consequently all violating connected sets lie within nine
rounds of exploration from the roots, using unmarked
degree-four labels and cores. The merged shared vertex
can be traversed by restarting at another root. Only labels
in this same neighborhood need be considered for designation:
restoring a dropped endpoint outside it could create a violation
only if a bounded connected witness reached that label, which
is impossible. Thus a single bounded neighborhood determines
whether any pair choice satisfies the full split test for any
eight-outside pattern. This gives a finite local search space
for a simultaneous obstruction, while leaving its feasibility
open.

The designation and bounded-cut test agreed with the original
flow on 1,539 sampled pair choices of shared cost at most four,
including both feasible and infeasible choices at every cost.

#### A sufficient test using only outside-label incidences

For a pair choice of shared cost four, assign each core's
first-side port indicators fractionally. Force exclusive
forbidden ports as before, and keep each port at an unmarked
degree-four label between \(1/4\) and \(3/4\). Then every such
label has total first-side weight between one and three,
regardless of how its four ports are connected. If the
assignment puts weight three at each core and weight two at
the merged shared vertex, it is feasible for the original
interval flow. Integrality of that flow gives an actual split.

This sufficient test needs just the outside-label incidences
at each core. Let \(b\) count its forced first-side ports,
\(s\) its shared ports, \(f\) its free ports at outside labels,
and \(n\) its ports at unmarked labels. The possible weight
on shared ports is the interval
\[
  [\max(0,3-b-f-3n/4),\ \min(s,3-b-n/4)].
\]
If any interval is empty the test fails. Otherwise the core
choices are independent and weight two is attainable exactly
when it lies between the sums of lower and upper endpoints.
Cores with no outside incidences have the singleton interval
zero and can be omitted. This test certified a pair choice
for all 5,845 sampled completions of the 28 tight patterns.

For an exhaustive search, a core type records only the two
labels per coordinate, replacing every unmarked label by the
same symbol. Two incidences at the same outside label are
forbidden in one coordinate at one core. The nonnegative
integer multiplicities of these types must account for exactly
\(4-d\) ports at each label of outside multiplicity \(d\).
For each candidate pair, a simultaneous obstruction to the
sufficient test requires one of three conditions: a type
with an empty interval occurs, the summed lower endpoint
exceeds two, or the summed upper endpoint is below two.
Scaling endpoints by four gives integer constraints for
all three alternatives. This formulation leaves out all
constraints on completion by unmarked labels. If it has
no solution for a pattern, every actual completion of
that pattern passes the full split test.

The initial integer-program search reported infeasibility for
25 of the 28 patterns, found two abstract profiles that fail
the quarter bounds for every pair, and timed out on the
remaining pattern. The infeasibility results are solver output
without independently checked certificates.

A stronger sufficient test keeps the same forced and shared
quotas but restricts sums instead of individual unmarked
ports. Assign every unmarked port at a nonroot core weight
\(1/2\). In each coordinate, choose any set of at most four
unmarked ports at distinct root cores. Require that their
sum, plus \(1/2\) per missing port out of four, is between one
and three. This covers any unmarked label in a completion:
its ports at root cores have distinct cores, and its other
ports each have weight \(1/2\). The interval flow again rounds
the fractional assignment.

For example, the outside triples
\(\{000,011,022,101,112,120,202,210\}\) admit the following
abstract core profile, where \(*\) denotes an unmarked
label. The weights in the last column are doubled and listed
in port order. They are for repeated pairs \((000,112)\)
and \((011,120)\).

| Core | First coordinate | Second coordinate | Third coordinate | Doubled weights |
| --- | --- | --- | --- | --- |
| 1 | \(*,*\) | \(*,2\) | \(*,1\) | \(0,1,1,2,0,2\) |
| 2 | \(*,0\) | \(*,*\) | \(*,1\) | \(1,0,0,2,1,2\) |
| 3 | \(*,1\) | \(0,1\) | \(0,2\) | \(2,0,0,2,2,0\) |
| 4 | \(*,2\) | \(*,*\) | \(*,*\) | \(2,0,0,2,2,0\) |
| 5 | \(*,2\) | \(*,2\) | \(*,*\) | \(0,0,1,2,2,1\) |

All six pair choices of shared cost four fail the quarter
test on this profile. The displayed weights put three at
each core and two in total on the shared ports. For each
coordinate the sum of deviations of the unmarked ports from
\(1/2\), using at most one per core, lies in \([-1,1]\).
Thus the stronger test succeeds for every completion of the
profile. It also succeeded on the second profile returned
by the integer-program search.

The [search script](search-tight-core-profiles.py) reproduces
the quarter-bound model and tests returned profiles against
the stronger sum bounds. To run it, compile the shared-port
enumerator and pipe its `--tight` output into the script.
A zero-based index selects a pattern, and `--time-limit`
sets the seconds allowed per pattern. The stronger linear
test bounds the four largest deviations of either sign in
each coordinate, taking at most one per core. It uses a
nonnegative threshold and one nonnegative slack per core.
The threshold contributes four times its value, and each
slack bounds the amount by which a port deviation exceeds
the threshold at that core.

The 72-pair pattern consists of two disjoint cliques of size
four, on disjoint labels in all three coordinates. A
90-second run of the full quarter-bound model timed out
without a profile. Restricting to the 24 pair choices whose
shared labels lie in one coordinate produced a profile
defeating all 24. Exact interval evaluation on that profile
found two passing choices among the other 48, so keeping
only same-coordinate shared labels loses a valid certificate.

#### Exact charge certificates for nine tight patterns

Scale each core interval by four and write it as \([l,u]\);
let \(s\) be the number of shared ports at that core. Charge
a candidate pair at this core the maximum of three amounts:
nine if the interval is empty (zero otherwise), the lower
endpoint capped at \(4s\), and \(4s-\max(0,u)\).
If the quarter test fails, the total charge is at least
nine. An empty interval already supplies nine. Otherwise
the capped endpoints equal the original endpoints, and the
failure is either that the summed lower endpoint reaches
nine or that the summed upper endpoint is at most seven.
In the latter case the summed shared capacity is sixteen,
so the third amount sums to at least nine.

Take nonnegative weights on the pair choices summing to
one. To prove some pair succeeds it suffices to find prices
on the outside labels such that at every possible core
type the sum of its prices covers the weighted charge, and
the sum of each price times its port count is below nine.
If every pair failed, their weighted total charge across
all cores would be at least nine. The price bound
contradicts this independently of how the ports are
grouped into cores.

The [saved rational certificates](tight-profile-charges.json)
give a total price of six for each of the zero-based patterns
17 through 25. The verifier checks the weights and inequalities
for every possible core type with exact rational arithmetic.
Pipe the enumerator's complete tight-pattern stream into
`search-tight-core-profiles.py --verify-charges` to verify all
nine. The same charge relaxation did not produce a certificate
for the 72-pair pattern.

#### Exact case splits for another sixteen tight patterns

For a fixed pair choice, keep the three charge components
separate. If the quarter test fails, the sum of at least one
component reaches nine. The sum of the per-core maximum also
reaches nine and remains a valid constraint. Under the
assumption that all pairs fail, branch on which of the three
component sums reaches nine for a selected pair. Each branch
can use that stronger inequality along with all maximum-charge
bounds and the exact label port counts.

At each leaf the certificate takes a nonnegative rational
combination of the charge inequalities and an unrestricted
rational combination of the label-count equalities. For
each core type the resulting coefficient is nonpositive.
The resulting right-hand side is positive, which contradicts
the nonnegative multiplicities of the core types. The
verifier checks all three children at every branch and all
core coefficients at every leaf. It does not use a solver
to check these certificates.

The [branch certificates](tight-profile-branches.json)
cover patterns 0, 1, 3 through 14, 26, and 27. Together
with the nine price certificates, they prove that 25 of
the 28 tight patterns always admit a full split. Patterns
15 and 16 need a stronger criterion than quarter bounds
on at least some profiles. Pattern 2 is the 72-pair case
and remains open in this analysis.

#### A regular completion defeats every bounded split

The eight-outside split criterion is not universal. Use the
outside triples \(\{000,011,022,101,112,120,202,210\}\).
In coordinates one and two, the six cores have port pairs
\[
  01,\ 23,\ 24,\ 34,\ 34,\ 34.
\]
In coordinate three they have
\[
  02,\ 13,\ 14,\ 34,\ 34,\ 34.
\]
Each label occurs exactly four times counting its outside
occurrences and its core ports. Each core uses two distinct
labels in each coordinate.

The independent pairs give 15 ways to choose two disjoint
pairs. Six have shared cost four, six have cost five, and
three have cost six. In all six cost-four choices, one pair
is \((000,112)\), and its partner is one of
\[
 (011,120),\ (011,202),\ (022,101),\ (022,210),\
 (101,210),\ (120,202).
\]
In every listed choice, all four shared ports lie at the first
core. Its other two ports are forbidden exclusively to the
color of \((000,112)\). Take that color's side as the first
side. The loss budgets are already exhausted by the four
shared ports, so the two exclusive ports must go to the
second side. The first core would then have to put three
of its shared ports on the first side, which exceeds its
budget of two. Choices of cost five or six also exceed
the combined budgets. Thus no pair choice admits the full
bounded split, even with arbitrary mixing of coordinates.

The two covering matchings still exist for this completion.
Use the pairs \((011,120)\) and \((022,101)\), whose shared
cost is six. With one-based coordinate numbers, the port
choices at the six cores are:

| Core | First matching | Second matching |
| --- | --- | --- |
| 1 | \((2,0)\) | \((2,1)\) |
| 2 | \((1,2)\) | \((1,3)\) |
| 3 | \((1,4)\) | \((1,2)\) |
| 4 | \((1,3)\) | \((1,4)\) |
| 5 | \((2,3)\) | \((2,4)\) |
| 6 | \((2,4)\) | \((2,3)\) |

Each column covers every core, uses distinct label vertices,
and avoids its pair's forbidden labels. The two columns
use different ports at each core. The covering-matching
extension therefore colors this completion with six colors.
A general eight-outside proof must handle incidences like
this through a certificate beyond the bounded split.

The direct matching argument covers a whole class of completions
around this counterexample. Suppose one core is fully marked by
outside labels, the other cores have at most six marked ports
in total, and each other core has at least two unmarked ports.
If two independent pairs permit distinct ports at the fully
marked core, reserve those ports and use only unmarked ports
at all other cores.

Indeed, ask for a bipartite subgraph of the unmarked ports with
degree two at each remaining core and degree at most two at
each label. For any subset of \(k\) remaining cores, sum over
labels the lesser of two and the number of incident ports
from the subset. When \(k\le2\) no label is truncated, because
each core meets a label at most once, and the sum is at least
\(2k\). When \(k\ge3\), each label has degree at most four,
so truncation retains at least half the ports. The subset
has at least \(6k-6\) ports, and \((6k-6)/2\ge2k\).
These are the flow cut conditions for the desired subgraph.
A proper two-edge-coloring of its paths and even cycles
gives the two unmarked covering matchings. The two reserved
marked ports extend them independently at the omitted core.

In both patterns 15 and 16 there are twelve marked ports.
For pattern 15 the fully marked core with profile
\((01,01,02)\) permits coordinate-two labels zero and one
for the pairs used above. For pattern 16 the fully marked
core with profile \((01,01,12)\) permits coordinate-two labels
one and zero for pairs \((000,121)\) and \((022,110)\).
Thus these profiles have a direct matching certificate
whenever the six remaining marked ports are distributed
with at most four on any one core.

#### Exhaustive certificates for patterns 15 and 16

The `--verify-exceptional` mode of the core-profile checker
enumerates every multiset of marked core profiles for these
two patterns. At each step take the least outside label with
remaining ports. Some remaining core must contain it, so
branch over all feasible core types containing that label.
While the least label stays the same, take types in
nondecreasing order. This removes permutations of cores
without excluding a multiset. The recursion ends when it
has used every marked port. Cores with no marked ports need
not be represented.

For each pattern the checker examines 297,118 multisets.
Of these, 296,706 pass the quarter-bound interval test,
396 pass the stronger unmarked-port sum test, and 16 pass
the direct covering-matching criterion. The linear solver
only supplies trial weights for the 396 profiles. The
checker recovers rational weights and verifies the core
and shared quotas, all forced-port values, and the sum of
the four largest deviations of either sign at distinct
cores. A failure to verify any weight stops the check.
The direct cases verify the marked port counts and the
two reserved ports and then use the unmarked flow argument
above.

Pipe the complete tight-pattern stream from the shared-port
enumerator into `search-tight-core-profiles.py --verify-exceptional`.
Together with the charge certificates this settles 27 of
the 28 tight outside patterns for arbitrary core incidence.
The 72-pair pattern 2 and the general eight-outside case
remain open.

#### Marked reservations for the two-four-clique pattern

In the direct matching argument, the required bound of six
remaining marked ports can be raised to eight, with any
number of reserved cores. The reserved matchings must use
only marked ports, and each other core must still have at
least two unmarked ports. For a three-core cut there are
at least ten unmarked ports, and truncating each label
degree to two retains at least two thirds, enough for
demand six. For a cut of \(k\ge4\) cores the retained
degree is at least \((6k-8)/2\ge2k\). Cuts of one or two
cores still need no truncation. Thus, whenever the marked
reservations exist, two covering matchings extend across
the unmarked remainder.

In pattern 2, the two outside four-cliques together leave
24 marked ports. Three fully marked cores consume 18,
leaving at most six outside those cores. Reserve any
additional core with at least five marked ports, so every
unreserved core has at least two unmarked ports. There is
room for at most one such additional core.

The checker enumerates all possibilities for the three
fully marked cores. In each coordinate they give three
unordered pairs of distinct labels, each label occurring
at most twice. It uses global core renaming to order the
first coordinate, and considers the other two in all
orders. For each configuration it checks the reserved
matchings with no additional core and with every possible
additional core carrying five or six of the unused marked
ports. The matchings use one marked port per reserved core
in each color, with distinct label vertices in each color
and distinct ports at each core. The two repeated pairs
are chosen among all disjoint independent pairs.

The [checker](check-two-clique-marked-component.py) verified all
285,912 configurations with three reserved cores and all
1,130,760 configurations with a fourth reserved core. This
settles pattern 2 when at least three cores are fully marked,
including all completions where marked and unmarked ports occur
on disjoint sets of cores. Completions with fewer fully marked
cores remain open.

#### Marked reservations when few cores have three marked ports

A second sufficient condition for the unmarked remainder is
\[
  \sum_u \max(0,m_u-2)\le2,
\]
where \(m_u\) is the marked port count at an unreserved core.
A set of \(k\) cores then has at least \(4k-2\) unmarked
ports. If it has at least \(4k-1\), truncating each label
degree to two retains at least half the ports, and rounding
up gives capacity \(2k\). If it has exactly \(4k-2\), the
sum of \(2\min(2,d)-d\) over its label degrees \(d\) is at
least two. It cannot be zero, since all nonzero degrees
would then be four, and it cannot be one, since then
exactly one degree would be odd. Thus the cut capacity
is at least \(2k\) in this case as well. This gives
two unmarked covering matchings by the same flow and
edge-coloring argument.

Call a core heavy here if it has at least three marked
ports. For the two-four-clique pattern, the
[marked reservation check](check-two-clique-heavy-cores.cpp)
verifies covering matchings on each of the following
collections of heavy core types, without using any unmarked
ports:

- One heavy core, or two heavy cores except two copies of
  the same three-port type.
- Three cores each with at least four marked ports.
- Four cores each with at least five marked ports.

Type collections respect the two-port capacity of each
marked label. The check covered 1,252 single types,
784,170 pairs, 77,298,084 triples, and 58,186,404 quadruples.

These reservations cover every completion with at most
four heavy cores. With four heavy cores, if at least two
have three marked ports, leave two such cores unreserved.
If all four have three, choose two distinct types to
reserve, which exist by the label capacities. If just
one heavy core has three ports, reserve the other three.
If the smallest marked count is four, leave one four-port
core unreserved. If every count is at least five, reserve
all four. With three heavy cores, reserve one when all
have three ports, the two largest when the smallest has
at most four and the largest has at least four, and all
three otherwise. With at most two heavy cores, reserve
both if necessary; two three-port cores can always be
left unreserved. In each case the unreserved excess
\(\sum_u\max(0,m_u-2)\) is at most two.

The same criterion covers exactly five heavy cores. If at least
four of them have four or more marked ports, reserve four and
leave the core of smallest marked count. That count is at most
four because there are only 24 marked ports. The stronger
four-core check allows every reserved type of size at least four.
It verified 149,718,929 configurations after using symmetry.
The first profile in the sorted four-core list can be taken
to be the least member of its orbit: otherwise a relabeling
would make the whole list lexicographically smaller. The
relabellings used are coordinate permutations, clique swaps,
and flips in exactly two coordinates within either clique.
Each preserves the outside triples and the covering criterion.

If exactly three heavy cores have four or more marked ports,
reserve those three and leave the two three-port cores. If
at most two heavy cores have four or more marked ports,
search for a three-core reservation that includes all of
them. The checker orders the larger profiles first, then
the three-port profiles, respecting the two-port capacity
of each label. It stops exploring a partial list as soon
as it contains a valid three-core reservation including
all the larger profiles. Such a reservation would work in
every five-core extension of that list: the two leftover
profiles would both have three ports. The exhaustive
search reached no five-core list with all eligible
reservations failing, for zero, one, or two larger profiles.
Thus the unreserved excess bound applies in every case
with five heavy cores.

#### Six heavy cores with at least two three-port cores

When there are six heavy cores, four of which have at least
four marked ports, reserve those four and leave the two
three-port cores. The four-core check above applies, and the
unreserved excess is two.

When there are at most three larger cores, the checker seeks a
four-core subset containing all of them. A reservation on all
four again leaves excess two. There is also a second way to
use the subset. Reserve both matchings on three of its cores
and leave the fourth, a three-port core, unreserved. The
unreserved excess is now three. If the fourth core has a
marked port that is admissible and unused by at least one of
the reserved colors, add just that port to the unmarked flow
graph. This restores excess two. If the resulting degree-two
subgraph uses that port, swap the edge colors on its component
as needed to give the port its available color. All other
edges in the component are unmarked, so that swap creates
no additional marked restrictions.

The checker orders the larger profiles first, uses the
minimum profile symmetry in the first group, and stops a
branch as soon as four of its profiles give either
certificate. It verified that every six-core profile in
the zero through three larger groups has a certificate.
For example, the profile masks \(273,290,530,545,1096,1096\)
have no four-core reservation but pass the single-port
repair check. Together these results settle six heavy
cores whenever at least two of them carry three marked
ports.

The repair also extends to two marked ports if one can be
assigned to each color, with each label available for its
assigned color after the reservations. If the ports share
a label, the two edges must have opposite colors. If their
labels differ, each marked label is a degree-one vertex
in the factor when used. If both are used in one component,
the path between their labels has even length, so the end
edges again have opposite colors. If they lie in separate
components their colors can be chosen independently.
This permits reducing the unreserved excess by two, using
two ports at different cores, before applying the same
flow bound.

For the remaining six-heavy case in which every heavy core
has four marked ports, all 24 marked ports are at those six
cores. Regard each marked label as a multigraph edge joining
its two distinct incident cores. For a fixed color pair,
the six permitted labels are six edges. A marked covering
matching for the color is equivalent to orienting these
edges with indegree one at every core. This is possible
exactly when each component of the permitted multigraph is
unicyclic, counting a pair of parallel edges as a cycle.
In that case orientations away from each cycle are forced
off the cycle, and each cycle has two directions. When two
colors both permit a label, their orientations of its edge
must point to different cores. This reduces compatibility
for a fixed pair choice to constraints on cycle directions.
It does not yet show that a compatible pair choice exists.

#### Six four-port cores with a disconnected marked graph

Consider six heavy cores carrying four marked ports each.
Then the marked multigraph on the six cores is four-regular,
with each of its 12 edges labeled by an outside label. If
it is disconnected, either one component has two cores,
or there are two components with three cores each. No
component can have one core because a core cannot use
both ports at a label. Thus it suffices to split the
12 labels into supports of sizes 4 and 8 or 6 and 6.
On each support, the checker enumerates sorted multisets
of four-port core types, requiring each support label
exactly twice and no other labels. Ordering the support
up to the outside pattern's symmetries suffices. Incidence
inside a side is allowed to be disconnected, so the search
also includes the case of three two-core components.

The `--disconnected` mode of the heavy-core checker
verified 7,776 profiles for a two-core side and 2,052
profiles for two three-core sides. On each profile it
finds either two covering matchings on the marked graph,
or two marked reservations on four cores and an extra
port on each of the other two. The extra ports must be
available to opposite colors after the reservations.
The two-port repair then reduces the unreserved excess
from four to two, even if the unmarked ports connect
cores on different sides of the original partition.

There are profiles in this case where even a single
repeated color cannot cover the six heavy cores using
only marked ports. One example is the following. Entries
give the marked labels by coordinate, with the remaining
slots unmarked.

| Core | Coordinate 1 | Coordinate 2 | Coordinate 3 |
| --- | --- | --- | --- |
| 1 | 1 | 3 | 1, 2 |
| 2 | 0, 2 | | 0, 3 |
| 3 | 0 | 1, 2 | 0 |
| 4 | 1, 3 | 0 | 1 |
| 5 | 3 | 0, 3 | 2 |
| 6 | 2 | 1, 2 | 3 |

Number the outside triples in the order
`000, 011, 101, 110, 222, 233, 323, 332`.
A Hall-deficient subset of cores for each independent
pair is shown below. For instance, for pair \((1,5)\)
cores 2, 3 and 6 jointly have fewer than three permitted
marked labels.

| First outside triple | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- |
| 1 | 236 | 2 | 236 | 5 |
| 2 | 236 | 236 | 236 | 145 |
| 3 | 145 | 145 | 4 | 1 |
| 4 | 236 | 236 | 236 | 145 |

Use outside pairs \((1,5)\) and \((2,8)\) for the repair.
At cores 3 through 6 reserve coordinate-label ports
\((2,1),(1,3),(2,3),(3,3)\) for the first color
and \((2,2),(1,1),(2,0),(1,2)\) for the second.
Add port \((1,1)\) at core 1 for the first color and
\((3,0)\) at core 2 for the second. The pair of added
ports meets the hypotheses of the two-port repair,
so the same proof works for arbitrary unmarked incidences.

#### Completing the six-heavy case

With six heavy cores and at most one three-port core, the
24 marked ports restrict the heavy counts to three lists.
They are six fours; one three and five fours, leaving one
marked port at a light core; or one three, four fours, and
one five. The dense-profile enumeration handles these
lists without choosing any unmarked incidences.

The checker orders the core masks. For six fours, take the
lexicographically least list under the outside symmetries.
Its first mask is least in its orbit, and no other mask can
have an orbit minimum below it: either possibility would
give a smaller list after a relabeling and sorting. With
a unique three-port core, only its own orbit is used to
fix the first mask. With four cores chosen, the remaining
two masks are enumerated directly. A label with two unused
ports must appear in both masks, and a label with one
unused port appears in exactly one. In the 23-port case
the checker tries all choices of the port assigned to a
light core before partitioning the remainder.

For each resulting profile the checker tries two marked
covering matchings on all six cores. It also tries reserving
four cores and adding a marked port at each of the other
two, available to opposite colors. In the latter check
the two unreserved marked counts sum to at most eight.
Their excess was therefore at most four, and the extra
ports reduce it to at most two. All other cores have at
most two marked ports, so the two-port repair extends
the matching to every core.

The `--dense` run verified 4,065,495 profiles with six
four-port cores and 92,401,398 profiles with one three-port
core. Combined with the six-heavy check that leaves two
three-port cores, this covers every six-heavy completion
of pattern 2. Seven or eight heavy cores remain possible.

#### Seven and eight heavy cores

Eight heavy cores must each have three marked ports. With
seven heavy cores, the excess over three per core is at
most three, so at most three cores have a larger type.
In either case reserve a subset of all but two heavy
cores, containing all larger types. If marked covering
matchings exist on this subset, both remaining cores have
three marked ports and their unreserved excess is two.

If the marked-only reservation fails, remove two three-port
cores from the subset and seek marked covering matchings
on its other cores. Each removed core supplies one extra
marked port, available to opposite colors after those
reservations. The four unreserved heavy cores now carry
three marked ports each, and the two-port repair reduces
their excess from four to two. The other unreserved cores
have at most two marked ports.

The `--sparse N K` mode groups profiles by their marked
count, with the \(K\) larger types first, and checks
\(K=0,1,2,3\) for seven cores and \(K=0\) for eight.
It enumerates the masks in sorted order within each group
and respects the two-port label capacities and the 24-port
total. It skips any prefix whose relabeled and sorted
image is lexicographically earlier: a full list in
the same orbit would then also have an earlier image.
A prefix with one of the reservations above is sufficient
for every completion of that prefix, since the omitted
heavy cores must all be three-port types.

All five searches closed without an uncovered profile. The
seven-core searches visited 215,614, 2,903,424, 7,603,376,
and 2,621,460 nodes respectively. The eight-core search
visited 3,211,857 nodes. These counts include partial lists
where a certificate pruned all completions. Together with
the checks for at most six heavy cores, this proves the
two-clique pattern for arbitrary core incidence. All 28
patterns of minimum shared cost four are now covered.

For the non-tight outside patterns, one core-profile test
can use the slack in both loss budgets directly. Give each
unmarked port weight in \([1/4,3/4]\), as above, and let
\(x_e\in[0,1]\) be the first-side weight of a marked port.
Require total weight three at each core, weight at most
two on ports forbidden to the first color, and complementary
weight at most two on ports forbidden to the second color.
An assignment based on the marked incidences alone extends
to any occurrence pattern of the unmarked labels: their
degree-four quotas follow from the port bounds. The
original integral flow then rounds the assignment. This
is a sufficient test for the non-tight patterns without
enumerating lost ports individually. Its universal
feasibility remains to be determined.

#### Exact quarter-bound loss formulas

The fractional test above reduces to three integer sums.
On a core let \(a,b,s\) count first-only, second-only, and
shared forbidden ports; let \(n\) count unmarked ports.
All other ports are free. The local minima of first loss,
second loss, and their sum, each multiplied by four, are
\[
 \begin{aligned}
 L &= [4(a+s-3)+n]_+,\\
 R &= [4(b+s-3)+n]_+,\\
 T &= 4s+[4(a-3)+n]_+ +[4(b-3)+n]_+ .
 \end{aligned}
\]
Here \([z]_+=\max(0,z)\).

Give every unmarked port its lower weight \(1/4\) before
allocating the rest of the core's weight three. To minimize
the first loss, prioritize second-only and free ports over
shared and first-only ports. The first loss is then the
shortfall of weight capacity outside its forbidden set,
giving \(L\). The complementary argument gives \(R\).
The sum of losses is \(b+s\) plus the first-only weight
minus the second-only weight. Filling second-only ports
first and first-only ports last simultaneously minimizes
the first-only weight and maximizes the second-only
weight, giving \(T\).

Both loss extrema can be attained while minimizing their
sum. In the preceding order, put the free ports before the
shared ports to attain \(L\), and put shared before free
to attain \(R\). Interpolation then gives the entire
segment of first-loss values from \(L\) to \(T-R\), at
total \(T\) in scaled units. The cores make independent
choices, so the aggregate test is exactly
\[
  \sum L\le8,\qquad \sum R\le8,\qquad \sum T\le16.
\]
The formulas agreed with the original fractional program
on all 210 local profiles and 500 sampled combinations.

#### An incidence-independent certificate for non-tight patterns

For any set of outside labels, let \(k_u\) be the number
of their ports at core \(u\). Since \(n_u\le 6-k_u\), the
sum of scaled costs \([4(k_u-3)+n_u]_+\) is bounded by
\(3\sum_u[k_u-2]_+\). This upper bound can be computed
without the core incidence. Align the ports of each label
in the first \(d\) ranks, where \(d\) is its degree in the
port graph. The resulting rank counts majorize the actual
core counts: on any \(t\) cores one label contributes at
most \(\min(t,d)\). The sum of positive parts at threshold
two is the maximum over \(t\) of the sum of the \(t\)
largest counts minus \(2t\). Hence the aligned ranks
give an upper bound for the cost.

Apply the rank bound to both forbidden sets to bound the
single losses, and to both exclusive sets plus four times
the shared cost to bound the total loss. A disjoint pair
choice passing all three bounds certifies every core
incidence of that outside pattern. Running the enumerator
with `--quarter-bound` certifies 74,633 patterns of minimum
shared cost zero, 24,417 of cost one, and 499 of cost two.
The rank bound alone certifies no pattern of cost three
or four. The previously proved tight cases use their
separate certificates.

#### Charge certificates for cost-three patterns

The exact quarter-bound formulas also give additive failure
charges. For a fixed pair choice with shared cost \(S\le4\),
put \(h=17-4S\). On a core with \(s\) shared ports, assign
the pair charge
\[
  \max\{hL,\ hR,\ 9(T-4s)\}.
\]
A failed quarter bound has \(\sum L\ge9\), \(\sum R\ge9\),
or \(\sum(T-4s)\ge h\), so its charge is at least \(9h\).
This permits combining pair choices of different shared
costs in one charge certificate.

An independent triple of outside vertices provides another
choice. A covering matching avoiding its forbidden labels
allows those three outside triples to share one color.
Write \(f\) for the number of forbidden ports at a core.
If no matching covers every core, Hall's theorem gives a
set of \(k\) cores adjacent to at most \(k-1\) allowed
labels. As each label has degree at most four, the set
has at most \(4(k-1)\) allowed ports. Thus it has at least
\(2k+4\) forbidden ports and the total charge
\(\sum [f-2]_+\) is at least four. A charge certificate can
mix these triple choices with pair choices.

Assign nonnegative weights to the choices and prices to
the outside labels. At each core type the sum of its
prices must cover the weighted charge. If the total price
over the marked ports is strictly below the weighted sum
of failure thresholds, at least one choice must succeed.
The numerical linear program proposes coefficients;
rounding them conservatively gives integer certificates,
and the checker verifies every inequality over the
complete set of core types. Use the enumerator's
`--shared-cost 3` stream with
`search-tight-core-profiles.py --verify-non-tight-charges cost-three-charges.json`.

The saved certificates cover 62 of the 2,080 patterns of
minimum shared cost three. All 62 passed integer
verification. Adding the triple charges to the linear
program did not increase that count on this run. The
remaining patterns require stronger charges or branching
on the individual failure modes.

For more cost-three patterns, the checker now branches on
the three separate pair-failure inequalities. Under the
assumption that every pair fails, the sum of the maximal
charge reaches the threshold for each pair. A branch
chooses a pair and adds one of its three individual
failure inequalities. At a leaf, nonnegative multipliers
on these inequalities and unrestricted multipliers on
the label-count equations give nonpositive coefficients
on every possible core type and a positive lower bound.
This is an integer contradiction. All three branches
must be verified whenever a pair is selected.

The branch certificates cover 1,563 cost-three patterns,
disjoint from the 62 certified without branches. The
verifier checked all 9,551 leaves. Pipe the
`--shared-cost 3` stream into
`search-tight-core-profiles.py --verify-non-tight-branches cost-three-branches.json.gz`.
The archive contains ordinary JSON with gzip compression.
The corresponding `--generate-non-tight-branches` mode
proposes exact certificates from the same pattern format.
The current search limits the tree depth, so remaining
patterns are not classified by its failure to find a
certificate.

#### Why a fixed outside choice often cannot work

Call an outside label exhausted if it has no core ports,
equivalently if its outside multiplicity is four. Suppose
a fixed repeated color forbids at least two unexhausted
labels in every coordinate. Select two of those labels
per coordinate and put their ports at one core. This
core has no port available for that color.

That single core can always be completed in the port
model. In each coordinate add fresh labels to reach
eight labels total. After reserving the chosen pair of
ports, the remaining label degrees total 22 and are
at most four. These degrees can be realized by 11
pairs of distinct labels. More generally, an even
degree sum with maximum at most half the sum admits
such a pairing by repeatedly decrementing the two
largest positive counts. If the maximum equals half
the sum, all counts attaining it are decremented;
otherwise the new maximum is already at most half the
reduced sum. Align the 11 pairs of each coordinate
arbitrarily across the remaining cores.

Every independent triple forbids three different
labels per coordinate. At most one of the three can
be exhausted, since two exhausted labels and the
third occurrence would require at least nine outside
triples. Thus every fixed independent triple can be
blocked on some completion. A fixed choice of two
independent pairs can escape this obstruction only
if each pair touches an exhausted label in at least
one coordinate. The two pairs must still be disjoint.
This necessary condition leaves the following counts
under `--fixed-choice-screen`.

| Minimum shared cost | Outside patterns | Eligible for a fixed choice |
| --- | ---: | ---: |
| 0 | 772,574 | 438,328 |
| 1 | 343,176 | 140,374 |
| 2 | 46,245 | 9,358 |
| 3 | 2,080 | 44 |
| 4 | 28 | 11 |

In particular, at least 575,988 patterns require adapting
the repeated color choice to the core incidence within
the covering-matching approach. This says nothing about
whether two colors can always be chosen after the
incidences are known.

#### Local matching bounds in the failure tree

The first full cost-three pass produced 1,563 branch
certificates and 62 unbranched certificates, with 17
patterns in both sets. Thus it covered 1,608 distinct
patterns, leaving 472; those are counts of the union,
not sums of certificate counts. The deeper branch pass
started from the deduplicated set.

An additional failure inequality can use only ports
allowed by both repeated colors. Give an allowed port
at a label of degree \(d\) an upper capacity
\(\min(1,2/d)\). If the capacity sum at each core is at
least two, choose fractional edge weights summing to
two at each core. The weights at any label then sum
to at most two. Integral bipartite flow gives a subgraph
of degree two at each core and degree at most two at
labels. Its two alternating colors give the disjoint
matchings. This test needs only marked incidences:
an unmarked port can use the lower capacity \(1/2\),
which is valid for any completion.

Likewise, for one independent outside triple, an allowed
port at a marked label of degree \(d\) can be given
capacity \(1/d\), with capacity \(1/4\) on unmarked
ports. If each core has capacity at least one, an
integral covering matching exists. Failure of either
local test requires at least one core below its local
capacity threshold. This gives another additive
zero-or-one charge with failure threshold one. These
rows, and the independent triple's Hall excess row,
can be included in the branch verifier. The generator's
`--branch-with-matching` switch uses those rows.

The deeper failure trees added 53 patterns and the
pass with local matching rows added 13 more. After
removing the 17 duplicate records, the archive has
1,612 branch certificates with 10,552 verified leaves.
Together with the 62 unbranched certificates this
covers 1,674 distinct cost-three patterns and leaves
406 uncertified.

#### A cost-three profile outside the quarter bounds

The outside triples \(\{000,001,111,122,212,230,321,332\}\)
have minimum shared cost three. Consider the following
core profile. An asterisk is an unmarked port.

| Core | Coordinate 1 | Coordinate 2 | Coordinate 3 | Doubled weights |
| --- | --- | --- | --- | --- |
| 1 | \(0,*\) | \(0,*\) | \(*,*\) | \(0,2,0,2,1,1\) |
| 2 | \(0,*\) | \(0,*\) | \(*,*\) | \(0,1,0,2,2,1\) |
| 3 | \(1,2\) | \(1,2\) | \(0,*\) | \(0,2,0,2,2,0\) |
| 4 | \(1,3\) | \(2,3\) | \(0,*\) | \(0,0,2,2,2,0\) |
| 5 | \(2,3\) | \(1,3\) | \(1,2\) | \(2,0,0,2,0,2\) |

All 26 pair choices of shared cost at most four fail
the quarter-bound loss test on these profiles. However,
the displayed rational weights satisfy the stronger
unmarked-port sum test for pairs \((000,111)\) and
\((122,230)\). They give each core weight three and
lose two per color. In each coordinate the sum of
deviations from \(1/2\), using at most one unmarked
port per core, lies in \([-1,1]\). This certifies the
profile for any completion of its unmarked ports.
The checker can now use these stronger sum bounds
with either a tight or a non-tight shared quota.

#### Anchoring a one-sided unmarked-port bound

The quarter bounds can be relaxed at a few known cores
while keeping an additive integer test. Pick a marked
label of port degree \(d\) as an anchor. A degree-four
unmarked label can meet at most \(d\) cores incident to
this anchor, since each core meets each label at most
once. Give the first-side weight of an unmarked port
lower bound \(r\) on anchor cores and \(t\) elsewhere,
where \(r\le t\) and \(dr+(4-d)t=1\). Then its total at
every unmarked label is at least one, independent of
the unmarked incidence. For \(d=1,2,3\) one can take
\[
  (r,t)=(0,1/3),\ (0,1/2),\ (1/6,1/2)
\]
respectively. The complementary weight can use a
different anchor, or retain its uniform quarter bound.
Each lower bound is at most one half, so they define a
nonempty interval on every port. This does not require
the two anchor sets to be disjoint.

Let \(\ell\) and \(u\) be the sums of the unmarked
lower bounds on the two sides at one core. In the
quarter-bound formulas, replace \(n/4\) by \(u\) in
the first-loss and first-only terms, and by \(\ell\)
in their second-side counterparts. The same two greedy
orders attain the loss extrema at minimum total loss,
so three additive bounds still suffice. Here they
are evaluated in twelfths.

For the cost-three example above, anchor the
first-side lower bound at label zero in coordinate
three. It has two ports, at cores 3 and 4. Leave the
complementary lower bounds uniform at \(1/4\). For the
pairs \((000,111)\) and \((122,230)\), the summed
minima in twelfths are \(3,24,48\), within the budgets
\(24,24,48\). Thus a single one-sided anchor already
certifies this profile even though its uniform-quarter
test fails for every pair choice. The
`--verify-anchor-example` mode checks both statements
with integer arithmetic. The asymmetric loss formula
also agreed with linear programming on 1,680 local
profiles and 500 sampled combinations.

The bounded searches which only added anchor choices
to the existing charge and branch tests produced no
new whole-pattern certificates. A useful next test
is whether they cover the exceptional profiles of
a pattern after an exact search rules out the other
profile types.

#### Quotienting the remaining patterns by all relabelings

The shared-port enumerator uses enough symmetry to avoid
repeating many configurations, but its output still
contains equivalent patterns. For example, it does not
quotient the third coordinate by every simultaneous
automorphism of the first two. The
[canonicalizer](canonicalize-outside-patterns.cpp) also
identifies those equivalent outputs.

Choose as first coordinate any partition with minimum
stabilizer size. This size is the product of the
factorials of the block sizes and the factorials of
the numbers of blocks of each size. Order its blocks
by decreasing size. Enumerate permutations of blocks
of the same size and permutations of vertices within
each block. In each resulting vertex order rename
labels by order of first appearance and put the
other two coordinate rows in lexicographic order.
Take the smallest result over all choices of first
coordinate and all such orders. This set of eligible
encodings is invariant under relabeling, and every
encoding represents the original pattern. Thus equality
of keys is equivalent to equality up to relabeling.

| Minimum shared cost | Enumeration records | Equivalence classes |
| --- | ---: | ---: |
| 0 | 772,574 | 152,512 |
| 1 | 343,176 | 83,354 |
| 2 | 46,245 | 9,039 |
| 3 | 2,080 | 167 |
| 4 | 28 | 10 |

Relabeling preserves the core-port hypotheses, all
matching choices, and their conclusions. A verified
certificate for one record therefore covers every
record in its class. The
[coverage tool](report-cost-three-coverage.py) takes the
compiled canonicalizer and reads the complete
`--shared-cost 3` stream. It counts classes represented
in the separately verified certificate files and with
`--pending` emits one outstanding record per class.

The deferred case-split pass added 33 direct certificates.
A deeper pass on just one representative per outstanding
class added four more. The verifier checked the resulting
1,649 branch certificates and their 12,553 leaves. With
the unbranched certificates and relabeling, 137 of the
167 cost-three classes are covered, corresponding to
1,722 of the 2,080 enumeration records. There are 30
remaining representatives to investigate.

#### Integer splits and exhaustive small profiles

The rational core-count relaxation can admit fractional
profiles even after every pair-failure disjunction is
satisfied. The verifier now also supports two-way
branches on integer multiplicities. At such a node,
one core type with multiplicity \(x\) is split into
\(x\le k\) and \(x\ge k+1\). These add the signed
unit inequalities \(-x\ge-k\) and \(x\ge k+1\).
Every integral profile follows one of the children,
and the same exact linear contradiction checks the leaves.
The `--branch-integral` generator found three certificates
among the four patterns for which the integer-program
screen reported infeasibility. Numerical infeasibility
alone adds no certificate.

The [quarter-obstruction records](cost-three-quarter-obstructions.json)
give 12 explicit marked multisets that fail the uniform
quarter test for every pair choice. The
`--verify-quarter-obstructions` mode checks their counts
and all of those failures, then checks rational weights
for a stronger unmarked-port certificate for each.
These multisets can occur in actual regular completions.
Add unmarked-only cores until the total core count is
even and each layer has at least eight unmarked slots.
The marked-port total in each layer is a multiple of
four, so the unmarked slots there number \(4q\) for
some \(q\ge2\). List them by core and label them cyclically
using \(q\) fresh labels. Each new label gets four ports,
and two unmarked slots of the same core get distinct
labels. Thus the uniform obstruction is realizable,
while the stronger certificate works for every
completion of the recorded marked profile.

Ten of the 30 outstanding classes had twelve marked
ports. The [small-profile worklist](cost-three-small-profiles.txt)
contains their representatives. Running the verifier
with `--verify-small-port-patterns` on this worklist
exhausted 297,118 core multisets per pattern. Of the
2,971,180 multisets, 2,969,651 passed the quarter
inequalities, 1,478 passed the stronger unmarked-port
test, and 51 had direct marked reservations. One class
also has an integer-branch certificate. Counting
each class once, these results bring coverage to
149 of 167 cost-three equivalence classes, with
18 remaining.

For the integer generator, use
`--generate-non-tight-branches --branch-integral --branch-depth 32 --branch-calls 600`
on selected representatives. The shared archive now has
1,652 branch certificates and 13,010 verified leaves.
The coverage count includes the small-profile worklist
after its separate exhaustive check.

#### Pruning the marked-profile enumeration

The same rank bound used on a whole outside pattern
also applies after placing a prefix of core types. For a
fixed pair choice, keep its exact three losses on the
chosen cores. In the residual rank bound use only the
unused ports of each label. The first and second rank
bounds add to the first and second losses respectively.
For the total loss, add four times the unused shared
ports and the rank bound on each exclusive label set.
If a pair fits all three budgets even after these upper
bounds are added, it certifies every completion of the
prefix. No residual profile below that prefix needs
further enumeration.

The [enumerator](enumerate-quarter-obstructions.cpp)
uses this test while branching on every possible type
containing the first remaining marked label. Consecutive
types with the same anchor are ordered to avoid
permutations of cores. The enumerator emits only full
profiles that fail all quarter-bound pair choices.
The Python `--verify-pruned-profiles EXECUTABLE` mode
runs it, checks the marked counts and quarter failures
at every emitted profile, and requires a rational
certificate from the stronger unmarked-port test.
The mode rejects an incomplete enumerator run.

On the 16-port example the unpruned check enumerated
19,455,312 core multisets. The pruned search visited
114,826 nodes, closed 85,827 prefixes by the rank bound,
and emitted the same 9,642 exceptional profiles.

The [pruned-profile worklist](cost-three-pruned-profiles.txt)
contains thirteen further certified representatives. Run
`--verify-pruned-profiles` with the compiled enumerator
and feed this worklist on standard input. Eleven searches
had no quarter-bound exception. The two others emitted
83 and 9,642 profiles respectively, all of which passed
the stronger fractional verifier. In total the worklist
covers 162 of the 167 cost-three equivalence classes
together with the earlier certificates. Five classes
remain outside that coverage.

Three more large searches completed. Two closed all
profiles with the quarter bounds alone, visiting
1,426,832,660 and 1,355,765,425 nodes respectively.
The third visited 2,663,114,728 nodes and emitted
1,488 residual profiles, each of which passed the
stronger fractional checker with exact rational
weights. They extend the same pruned-profile
worklist to sixteen representatives.

The cost-three coverage is now 165 of 167 equivalence
classes, corresponding to 2,078 of the 2,080 enumeration
records. The remaining representatives are
`00112234 01012322 01102333` and
`00112233 00121323 01233223`.

The second-to-last cost-three representative,
`00112233 00121323 01233223`, is now verified. Its
search visited 4,161,595,567 nodes and closed
4,124,900,244 prefixes with the rank bound. All 2,244
residual profiles passed the stronger fractional
checker with rational weights. This leaves only
`00112234 01012322 01102333` from the 167 cost-three
classes.

For large searches the [enumerator](enumerate-quarter-obstructions.cpp)
can divide the first anchor's type choices among
`--shard INDEX COUNT`, using zero-based indices.
Every root choice belongs to exactly one shard. The
Python verifier runs them with `--profile-shards COUNT`
and checks every shard's output before accepting the
pattern. Trying the most recent successful candidate
first shortens the search at many nearby nodes without
changing which prefixes are certified.

The search on `00112233 00121323 01233223` also finished.
It visited 4,161,595,567 nodes and pruned 4,124,900,244
prefixes. Each of its 2,244 residual core profiles
passed the stronger fractional checker. Thus 166 of
167 cost-three equivalence classes are verified. The
only outstanding representative is
`00112234 01012322 01102333`.

#### Starting the cost-two worklist

For shared cost two, the canonicalizer yields 9,039
distinct classes. The same pruned enumeration applies
without changing the loss budgets or matching argument.
A first pass checked all 382 classes with at most
twelve marked ports. A bounded pass over larger
classes keeps only cases for which the enumerator
finished within the 0.15-second enumeration limit
and every residual profile passed the rational
verifier. A timeout leaves the class open.

The [cost-two worklist](cost-two-pruned-profiles.txt)
initially contained 4,036 verified canonical representatives of
the 9,039 classes. This includes all 382 classes with
at most twelve marked ports. In the bounded pass on
larger classes, only enumerations that finished within
the per-pattern limit and had at most 400 residual
profiles were retained for checking. All 501 residual
profiles across the initial worklist passed the stronger
rational verifier. These counts include any classes
also covered by the earlier rank bound. Feed the
worklist to `--verify-pruned-profiles` to replay it
without the exploratory time or residual limits.

A second pass attempted all 5,003 remaining classes, allowing 0.6 seconds
for each enumeration and up to 2,000 residual profiles per class. It verified
1,533 more classes and 4,343 residual profiles, bringing the worklist
to **5,569 of 9,039** classes. The remaining 3,470 classes are open.

Use `--profile-memo` with `--verify-pruned-profiles` to cache certified
subtrees separately within each shard. The cache key records the remaining
degrees, the lower bound on the next core type, and the losses of each
candidate. An already over-budget candidate stays over budget. A subtree
enters the cache only when it emits no residual profiles, so different
prefixes still emit their own exceptions. The cache clears at 500,000 entries.
On three completed cost-three cases, cached and uncached runs emitted identical
residual masks in the same order. For the two larger comparisons, the cache
reduced node counts from 46,305,172 to 31,510,974 and from 20,829,126 to
12,954,826.

For the last cost-three class, `--profile-symmetry` restricts the first
anchor's core type to an orbit minimum. The enumerator maps outside
vertices and coordinate layers, retaining only bijections of the labels
that preserve the first marked anchor. The maps preserve label degrees,
core types and candidate losses up to relabeling. Choose an image of a
profile whose smallest core type containing the first anchor is as small
as possible. That type must minimize its orbit. Otherwise a map sending
it to a smaller type would give an image with a smaller first core.
Every profile therefore has an image whose first core is tested. The
first-anchor test reduces 605 root types to 168 for
`00112234 01012322 01102333`. The usual shard indices still refer to the
unfiltered choices. Use the same options for all shards.

For local runs on this host, build with
`c++ -O3 -march=native -std=c++17 problems/mo-143656/enumerate-quarter-obstructions.cpp -o /tmp/enumerate-quarter-obstructions`.
The native build avoids library calls for population counts. It emitted
byte-identical results on three completed cases, and took 3.05 and
1.05 seconds on the larger two, compared with 5.68 and 2.11 seconds
without `-march=native`. Use a generic build if the binary needs to
run on a different CPU.

On the 16-port example, the symmetry search emitted 5,613 exceptional
profiles. An independent orbit comparison equated those to all 2,866
orbits of the 9,642 exceptions from the unrestricted search. The
two-shard Python verifier also accepted all 83 residual profiles on
`00112233 00121323 01022012` with memoization and symmetry enabled.

A third cost-two pass uses memoization with a 1.5-second enumeration
limit and at most 3,000 residual profiles per class. At the first
checkpoint it had finished 648 of its 3,470 attempts and certified
323 more classes and 5,061 residual profiles. The saved worklist
covered 5,892 of 9,039 classes at that checkpoint. After 3,470
attempts, it had certified 559 classes and 5,061
residual profiles. The enumeration worklist now holds 6,122 classes
after excluding classes already covered by separate certificates.

The separate [charge certificates](cost-two-charges.json) cover 1,106
classes outside the enumeration worklist. The first charge pass supplied
163 certificates in 594 attempts. The next 2,537 attempts yielded 1,138
certificates, of which 943 covered classes still outside the saved
worklist. To replay the saved certificates, feed the JSON keys to
`--verify-non-tight-charges`. The verifier checks the integer charge
inequality on every core type.

The [cost-two failure branches](cost-two-branches.json) cover 16
additional classes from a 24-class sample that neither bounded
enumeration nor the initial charge pass verified. The exact branch
verifier checked all 104 leaves. Replay this file with
`--verify-non-tight-branches` and its JSON keys as the pattern stream.
The combined cost-two coverage is **7,244 of 9,039** classes.

For the last cost-three pattern, conditional charges certify
27 of its 168 symmetry-reduced root types. Fix the chosen first core.
It consumes an exact vector of marked ports and contributes a known
amount to every necessary failure inequality. Subtract these amounts
from the degree vector and failure thresholds before checking the
ordinary integer charge inequalities on the remaining cores. These
certificates therefore work for every completion of the fixed core.
Feed `00112234 01012322 01102333` to
`--verify-root-charges problems/mo-143656/cost-three-last-root-charges.json`
to recheck the first-core certificates. Root masks 5, 33, 259
have conditional failure-branch certificates in the same file.
Each branch subtracts the fixed core's contribution to its particular
failure inequality before checking its integer contradiction. The
file now certifies 30 root types.

To combine the verified root charges with the residual exact search, run

```sh
printf '%s\n' '00112234 01012322 01102333' |
  python3 problems/mo-143656/search-tight-core-profiles.py \
    --verify-pruned-profiles /tmp/enumerate-quarter-obstructions \
    --profile-memo --profile-symmetry \
    --profile-root-charges problems/mo-143656/cost-three-last-root-charges.json
```

The Python driver checks every supplied certificate before it asks the
enumerator to omit those root masks. Root omissions leave shard numbering
unchanged. The enumerator's counts cover the remaining search, and its
exceptional profiles still go through the rational verifier. To replay one
completed shard through the Python verifier, add
`--profile-shards 128 --profile-shard-index INDEX` to that command.

With `--shard INDEX 128` and the verified charge omissions, shards
4, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 39, 44,
45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 57, 59, 61, 62, 63, 64, 65, 66,
67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84,
85, 86, 87, 88, 89, 95, 96, 97, 98, 100, 101, 102, 103, 105, 106, 107,
108, 112, 113, 114, 115, 117, 119, 120 completed with no residual
profiles.
They certify 107 additional root types. Together with the 30 first-core
certificates, this covers **137 of 168** symmetry-reduced root types for
the last cost-three pattern.

Some root types also completed after the larger shards containing them
timed out. With `--profile-shards 605 --profile-shard-index INDEX` and
symmetry enabled, indices 6, 7, 8, 41, 42, 43, 60, 90, 91, 92, 93, 188, 261, 262, 263, 297, 298, 316, 602, 603
returned zero residual profiles. The combined coverage is
**157 of 168** symmetry-reduced root types.

For a slow first-core shard, add `--profile-second-shard INDEX COUNT`.
This partitions the next anchored core by its position in the ordered
type list. The disjoint union of all second-shard indices is the
original shard. Memoization excludes the first-core node in this
mode, since its search only visits a slice of the second-core choices.
On the 16-port example, three second shards reproduced the exact
multiset of 9,642 unrestricted exceptions. The Python verifier also
checked a selected second shard containing all 83 exceptions of
`00112233 00121323 01022012`.


When the first core is the singleton first anchor, the symmetry search
also minimizes the second core under maps fixing its anchor. These
maps fix the chosen singleton, which is already the smallest possible
first-core type. Thus they preserve the first-core branch. The second
core of the lexicographically least image of any completion must be
minimal under those maps. Shard assignment still uses the original
type positions. On shard 0 of 64 of the 16-port example, the extra
symmetry reduced the visited nodes from 17,818 to 9,600 and preserved
all 351 emitted exceptions.
