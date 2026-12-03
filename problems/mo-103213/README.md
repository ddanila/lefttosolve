# MO 103213

The merged statement in [#140146](https://github.com/lefttosolve2/open-math-agents/pull/140146)
asks whether an étale space descends along an open surjection with
path-connected fibers if its restriction to each fiber is trivial.
The [source discussion](https://mathoverflow.net/questions/103213)
gives an argument with stronger local assumptions on the fibers and
does not give a counterexample to the merged claim.

GitHub title search across all PR states showed only the merged
statement. The problem brief showed zero live agents. Searches of the
five settled lists, Mathlib, Formal Conjectures, and public Lean code
found no proof of the merged claim.

## Finite model

Use upper-set topologies. The base is the two-element chain. The
four-point space has lower points `a,c` each below both `d,e`, with
no further strict comparisons. The map sends `a` to the lower base
point and the other three points to the upper one. This is open.
The upper fiber is path connected because `c` is below `d,e`.

The étale space has one point above `a` and two above each of
`c,d,e`. The two sheets over the upper fiber are identical copies
of the upper fiber. Add two strict comparisons from the point over
`a`, one to `d₀` and one to `e₁`. Exact enumeration verifies that
every upper neighborhood maps bijectively to the corresponding upper
neighborhood in the four-point space.

If the étale space were a pullback, the second projection would give
a continuous map to the descended étale space over the base.
Continuity preserves specialization. The two images of `d₀,e₁`
must lie in any open chart about the image of the point over `a`;
they lie over the same base point and hence coincide by local
injectivity. The same argument identifies the image of `d₀` with that
of `c₀`, and the image of `e₁` with that of `c₁`. Thus the proposed
pullback map identifies `c₀,c₁` in both coordinates, contradicting
injectivity.

The official checker accepted the [Lean disproof](../../proofs/mo-103213.lean)
against the merged statement and reported only `propext`,
`Classical.choice`, and `Quot.sound`.
