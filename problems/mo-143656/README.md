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
