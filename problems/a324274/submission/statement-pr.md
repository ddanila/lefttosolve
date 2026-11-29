Formalizes the infinite-walk conjecture in [OEIS A324274](https://oeis.org/A324274), using the greedy move rule from [OEIS A324273](https://oeis.org/A324273).

The walk from square 2 is infinite. Every infinite walk first reaches the top row at square 2 and then agrees with the walk started there. The Lean statement uses coordinates, with square 2 at `(1, 0)`. The complete proof passed the official checker locally.
