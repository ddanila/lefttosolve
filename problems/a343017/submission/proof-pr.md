## Proof

The sequence satisfies `a(n) = O((1863/1000)^n)`, with
`1863/1000` strictly below the base of Maas’s published bound.

The proof uses the exact rank of each next term among the
missing subset sums. Reflection gives Maas’s baseline update.
Two middle gaps give a stronger update immediately. With at
most one middle gap, counting early reflected gaps gives a
different stronger update two stages later. The two cases
supply an improved update in every eight-step block.

The block comparison uses a positive six-coordinate vector.
Lean checks both rational matrix inequalities and transfers
them to the real inequalities used in the growth induction.
