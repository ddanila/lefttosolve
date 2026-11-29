Proves the mating-time conjecture in [OEIS A326169](https://oeis.org/A326169).

Kernel-checked simulation checkpoints give 27 mating events before iteration 156 and a mating event in each iteration from 156 through 223. Forty selected ants at iteration 224 follow an eight-step cycle. In every phase they occupy the same set of cells and include an opposite-sex pair. All these cells therefore flip regardless of additional ants, so the selected ants follow the same paths in the full simulation. Induction gives a mating event at every subsequent iteration. The final counting argument converts this into the formula for `Nat.nth`.

The checkpoint certificate passed the official checker with four Lean threads in 431.66 seconds at 5,884,352 KiB peak RSS. The axiom audit reports `propext`, `Classical.choice`, and `Quot.sound`.
