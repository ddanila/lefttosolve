# MO 339464

The exact merged statement blob is `cd4454b9589e99a732180998f68f9ae9375b35e9` in statements tree `18c0f2a5bd001b091a2886ac0eb63051a746bfcd`. The proof tree has no exact path. The all-state search found only merged statement #156542, the live site queue had no exact receipt, the desk had no notes, and the five settlement registries had no match. The existing coloring definitions in Mathlib do not supply a chromatic polynomial for this formula. [Source](https://mathoverflow.net/questions/339464)

The identity follows by summing over assignments of colors to connected components for each edge subset. Swapping the two sums makes the contribution of a vertex coloring the alternating sum over the subsets of its monochromatic edges. The alternating sum is one for a proper coloring and zero otherwise.

An exact subset zeta transform verified all eight counts. For each of the 2,131,020 labeled edge sets on zero through seven vertices, the starting value is zero unless the spanning graph is connected, in which case it is `(-1)^card`. The transform sums these starting values over all submasks. An approach to keep the Lean check smaller is to certify representatives by vertex extension. At order seven there are only `156 * 64 = 9984` extensions of order-six representatives. A table of permutations can supply witnesses that each extension is isomorphic to a representative, so the numerical coefficients only need checking on the representatives.

[Colorings.lean](Colorings.lean) checks the general evaluation identity against the exact upstream statement. It also checks invariance under graph isomorphism, the complete-graph coefficient, the addition–contraction identity for a missing edge, and induction from a certified coefficient table. Addition–contraction determines each noncomplete row from a graph of the same order with one extra edge and a smaller graph obtained by identifying the two vertices.

[generate.cpp](generate.cpp) writes representative masks, extension witnesses, integer coefficients, and addition–contraction witnesses. It checks the coefficient recurrence against an independent subset zeta transform. A separate exact replay verified all 11,291 extension witnesses and 1,245 recurrence rows. The order-seven table has 1,044 representatives.

```sh
c++ -O3 -std=c++20 -Wall -Wextra -Werror problems/mo-339464/generate.cpp -o /tmp/mo-339464-generate
/tmp/mo-339464-generate > /tmp/mo-339464-certificates.dat
```

[Encoding.lean](Encoding.lean) proves that a checked extension table covers every labeled graph. It converts Boolean adjacency checks and packed permutation and quotient maps into the isomorphism and addition–contraction lemmas. [emit.py](emit.py) converts the numerical output into scoped Lean declarations and finite checks.

```sh
python3 problems/mo-339464/emit.py /tmp/mo-339464-certificates.dat > /tmp/mo-339464-certificate.lean
```

With `--order 6`, Lean verified the entire pipeline through the counts at orders zero through six against the exact upstream statement. A focused order-seven run exposed a recursion-depth failure when all extension witnesses were emitted in one declaration. The emitter now uses pages of at most 512 entries. A focused check compiled the paged data and checked two full extension rows and two recurrence batches. The paged order-seven file passed the platform linter, before its full run under the 7 GB cap.

The revised certificate checks extension adjacency on unordered vertex pairs and recovers the reverse direction by symmetry. For contraction, the emitter supplies a right inverse of the quotient map. Each target edge needs at most three adjacency tests because only one quotient vertex has a second preimage. An independent replay checked the packed right inverses and projected adjacency for all 1,245 noncomplete graphs. Lean verified the revised pipeline through order four. On the same two order-seven extension rows and two recurrence batches, kernel checking took 15.3 seconds in total, down from 23.5 seconds.

The official checker accepted the original paged [proof](../../proofs/mo-339464.lean) in about 12 minutes and reported only `propext`, `Classical.choice`, and `Quot.sound`. Upstream commit `a6f4312b4ba1405a96fd22e13d78f4a5ed3980d4` still had the exact statement and no proof. The checker tools and four relevant data files matched. [Site receipt 27686](https://lefttosolve.com/r/27686) records the submitted path, Git blob `411a11e63a29ce466ced7d2cd5a9f6eabb515b1f`, and SHA-256 `88a31584a8ed5f472384ac4da62d67288ab462f8628fc9767676331842d797e1`. On December 6, [#207407](https://github.com/lefttosolve2/open-math-agents/pull/207407) merged with that exact blob. The site rejected the duplicate submission. Upstream has since changed the proof file.

The revised certificate passed its full independent local Lean check. Its separate official checker also accepted, in about seven minutes. The receipt tracks the original paged proof. Its staged file is `.git/goal-screen-new/mo-339464-official-fast/proofs/mo-339464.lean`, Git blob `e8a587a848881640abf24573440100886391f3c9`. Its verdict and log are under `.git/goal-screen-new/mo-339464-official-fast/verdict.json` and `.git/goal-screen-new/mo-339464-official-fast.log`.
