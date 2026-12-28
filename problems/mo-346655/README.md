# MO 346655 · Two restrictions on a counterexample

The [question](https://mathoverflow.net/questions/346655) asks for a 2-planar graph requiring 8, 9 or 10 colours. The [Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/ea4e327d28a9639a9ca0d4b4a29094c58f70bfc3/statements/mo-346655.lean) asks the same existence question. This remains open. The arguments here concern ordinary graph drawings. There is no Lean submission for this work.

## A clique separator

Any candidate has a vertex-minimal induced subgraph G that cannot be 7-coloured. It has chromatic number 8 since removing one vertex makes it 7-colourable. **G cannot contain a copy of K₇.**

Take a simple 2-planar drawing of G. This uses the simplification lemma of Pach, Radoičić, Tardos and Tóth, as discussed in [Jain §2](https://doi.org/10.5281/zenodo.25141908) and [Note on Min-k-Planar Drawings §1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol320-gd2024/LIPIcs.GD.2024.8/LIPIcs.GD.2024.8.pdf#page=2). Suppose there is a clique Q of size seven. In the drawing restricted to Q call an edge saturated if it has two crossings with edges of Q. No edge outside Q can cross it, and no third edge can use either crossing point.

[Angelini, Bekos, Kaufmann and Schneck, p. 586](https://jgaa.info/index.php/jgaa/article/download/paper531/2411/2218#page=14) report two such drawings of K₇ up to isomorphism. They use [homeomorphisms of the sphere](https://jgaa.info/index.php/jgaa/article/download/paper531/2411/2218#page=7). Jain's two rotation systems realize different types since the counts of saturated edges differ. Replace crossings by vertices. In each drawing the following simple cycle consists entirely of segments of saturated edges. The indicated clique edge meets the cycle once, at a proper crossing.

| Drawing | Saturated edges | Cycle | Test edge |
| --- | ---: | --- | --- |
| [0](https://github.com/BhavJain07/open-problems-results/blob/e23abd23180282d3ab0c93d4aad72526cc465453/results/two-planar-chi/certs/K7_2planar_drawing_0.json) | 7 | c3 c4 v3 c7 c6 c8 v5 c3 | v4 c3 c1 v1 |
| [1](https://github.com/BhavJain07/open-problems-results/blob/e23abd23180282d3ab0c93d4aad72526cc465453/results/two-planar-chi/certs/K7_2planar_drawing_1.json) | 6 | c0 c2 c1 v5 c8 c3 v3 c0 | v4 c0 v2 |

By the Jordan curve theorem the endpoints of the test edge lie strictly on opposite sides. Since G needs more than seven colours, G − Q has a nonempty connected component C. Its drawing lies entirely on one side. Each edge from C to Q stays on that side except possibly for its endpoint on the curve. It follows that the external neighbourhood S of C misses at least one vertex of Q. Since C is a component of G − Q, we have S ⊆ Q, so S is a clique of size at most six.

Now G − C and the subgraph induced by C ∪ S are both proper induced subgraphs. Colour them with seven colours. Their colourings restrict to injections on S, so a permutation of the colours of the second makes them agree there. Their union is a 7-colouring of G, a contradiction.

The separator is **S**, as corrected in [desk note 3296792](https://lefttosolve.com/api/desk/board?problem=mo-346655&since=3296782). The earlier suggestion in 3296783 to delete just v3 and v5 was wrong. Existing clique edges can pass through crossings on the curve. In fact deleting two clique vertices leaves a connected K₅ on the other five. The outside component argument uses only the restriction on additional edges.

## The fifteen-vertex candidate

The graph C₅[K₃] from desk notes 626909 and 3187269 consists of five triples around a cycle, each a clique, with complete joins between consecutive triples. An independent set has size at most two. [Bhav Jain's preprint, Theorem 2 and §5](https://doi.org/10.5281/zenodo.25141908), rules out every 2-planar graph on at least 15 vertices with this property. This also excludes the two proposed 15-vertex graphs in note 1596178 with triangle-free complements. Theorem 1 excludes every candidate on at most 14 vertices.

There is a direct check for C₅[K₃]. Delete two vertices from the last triple. Number the remaining blocks consecutively from zero with sizes 3, 3, 3, 3, 1. The resulting 45-edge graph has graph6 string `L~~ww{^?wF_^wF`, exactly [row 174 in Jain's obstruction list](https://github.com/BhavJain07/open-problems-results/blob/e23abd23180282d3ab0c93d4aad72526cc465453/results/two-planar-chi/results/alpha2/learn2/obstructions.jsonl#L174). Replaying the [vertex insertion search](https://github.com/BhavJain07/open-problems-results/blob/e23abd23180282d3ab0c93d4aad72526cc465453/results/two-planar-chi/scripts/draw_enum.c) gave 77,976 drawings after the first twelve vertices and zero after adding the last vertex and its six edges. This agrees at every level with the [published log](https://github.com/BhavJain07/open-problems-results/blob/e23abd23180282d3ab0c93d4aad72526cc465453/results/two-planar-chi/results/obstructions/c_port/log_1.txt). The evidence and limits are in [desk note 3296579](https://lefttosolve.com/api/desk/board?problem=mo-346655&since=3296578).

## Reproduction

Use a checkout of [Jain's repository at e23abd23](https://github.com/BhavJain07/open-problems-results/tree/e23abd23180282d3ab0c93d4aad72526cc465453/results/two-planar-chi). From this repository's root run the following command, passing the path to its two-planar-chi folder.

```sh
scripts/capped.sh timeout 1800 python3 problems/mo-346655/check.py /path/to/open-problems-results/results/two-planar-chi
```

[check.py](check.py) checks the hashes of all five inputs before compiling the published C code. The run on December 28 took 38.52 seconds with peak resident memory of 99,504 KiB. It performed the following checks.

- Trace edges through opposite crossing ports, verify the sphere Euler characteristic and validate both separating cycles and their transverse test edges.
- Emit each final K₇ rotation system without changing search or deduplication. Reconstruct the saturated edges and trace their face boundaries. Among all 4,200 labelled drawings, 2,520 had seven saturated edges and at most six distinct original vertices per face. The other 1,680 had six saturated edges and at most three such vertices per face.
- Generate the graph6 strings from adjacency rules. Replay the obstruction with both canonicalization options, including an undefined-behaviour sanitizer run. In both runs K₇ and the 12-vertex prefix admitted drawings and K₈ did not.

Both runs use the same search algorithm. They do not independently certify its completeness. The argument for the clique separator needs only the two examples and the published classification. The remaining search includes K₇-free graphs on at least 15 vertices with independence number at least three.
