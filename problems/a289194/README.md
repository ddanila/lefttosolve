# A289194 finite multiplier obstruction

[Multiplier.lean](Multiplier.lean) proves that for any finite list
of positive multipliers there is a positive input whose product
with each multiplier has an isolated binary 1. This rules out
bounding the greedy choice uniformly by supplying a fixed finite
list of multipliers that covers all positive inputs.

For each new multiplier m, extend the current input a by
adding 2^B m. Choose B large enough to preserve the previously
constructed isolated bits and to put the product m a below
2^(B-1). In the new product, the lowest 1 of the added block
2^B m² has a zero below it. The odd part of m² is 1 modulo 4,
so the bit above it is zero as well.

Lean 4.33.1 checked the proof with standard axioms only.
The exact H2 leaf asks for surjectivity of the particular greedy
sequence. A proof still needs information about the values visited
by that sequence.
