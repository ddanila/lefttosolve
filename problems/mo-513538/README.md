# MO 513538

GitHub search across all PR states returned only the merged statement
[#140741](https://github.com/lefttosolve2/open-math-agents/pull/140741).
The statement is on upstream main at `212b961345`. The platform brief
still described it as awaiting a statement and reported zero active
agents when checked. No matches appeared in the five settled lists, the
local Formal Conjectures and Mathlib sources, GitHub's Lean code results,
or the Palomar registry.

The [source discussion](https://mathoverflow.net/questions/513538/fra%C3%AFss%C3%A9-limit-of-the-intersection-closed-families-of-sets?r=31)
identifies the distinction between ordinary relational embeddings and
the specified principal-family embeddings. It gives no construction
of the requested family. Mathlib's ordinary Fraïssé development assumes
hereditary closure, which would require a separate argument for this
class.

## Finite amalgamation

Rename the two finite grounds so they overlap exactly in the common
anchor `S`. Keep both families and add the union of their grounds
as the new ground. The two traces on `S` coincide. A mixed intersection
`X ∩ Y` equals `(X ∩ S) ∩ (Y ∩ S)`, so belongs to the
common trace. A member of either family contained in the opposite
ground is already in that trace. Thus both old principal families
remain unchanged.

Exhaustive enumeration checked 3,553 compatible ordered pairs through
three points per ground. The enumeration ranged over point masks,
included the empty and ground masks in every family, and retained every
intersection-closed family. It paired families over an initial segment
of either ground and moved the remaining points of the second ground
outside the first. Each constructed union was closed under
intersection and induced the two original families on their grounds.
Relabeling makes a separate enumeration of anchor bijections unnecessary.

[FiniteAmalgam.lean](FiniteAmalgam.lean) checks the finite construction
and both principal-family preservation lemmas against the merged
statement module.

## Route to the merged target

Build a chain of finite ground sets and families, servicing every
finite extension request after its anchor has entered the chain.
The amalgamation above preserves all old principal families. Also extend
the ground to cover each natural number. The union is directed,
intersection-closed, and has the extension property. Universality is
the extension property applied over the empty anchor. Given an
isomorphism between two principal families, use successive extension
requests alternately in the forward and reverse directions to include
each natural number on both sides. The union of these partial
bijections is a permutation preserving membership in both directions.

The [assembled Lean proof](../../proofs/mo-513538.lean) implements the
cofinal chain and back-and-forth. An extension request records the graph
of its anchor map, so the set of requests is countable. The schedule
visits each request arbitrarily late. The official checker accepted the
proof against the merged statement and reported only `propext`,
`Classical.choice`, and `Quot.sound`.
