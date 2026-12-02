# A284516 admissible continuation

The [statement in PR #149826](https://github.com/lefttosolve2/open-math-agents/pull/149826)
asks for an earliest injective sequence of positive integers starting at 1,
with legal concatenated digits, that contains every intrinsically possible
term. The [OEIS entry](https://oeis.org/A284516/internal) gives examples of
locally consistent choices that prevent any continuation.

## A legal infinite sequence exists

Repeat the digit block `1213200300` from the start. In each block the two
1s are at distance 2, the two 2s at distance 3, and the two 3s at distance 4.
Occurrences across adjacent blocks have larger distances. Each zero has an
adjacent zero. All these witnesses lie within the same block, including
at the beginning of the one-sided stream.

Split the first block into `1 | 2 | 13 | 200300`. Following that block,
take one whole block as the next term, two whole blocks as the next, then
three, and continue. All terms are positive and distinct, since their
decimal lengths increase after the two distinct single-digit terms.

## The earliest sequence exists and begins 1, 2, 13

Recursively choose the least next term among prefixes admitting an
infinite admissible continuation. The construction above initializes this
recursion. Its limit is admissible. Positivity and distinctness hold
on each finite prefix. The nearest-copy constraint at digit position
`i` concerns only positions at distance at most 10, so it holds whenever
a chosen prefix covers the whole test window. The least extendible
choice at each boundary gives the earliest sequence.

The witness stream shows that `1,2,13` has an admissible continuation.
The second term cannot be 1 again. After `1,2` the next digit must be 1,
since the initial 1 needs a partner at distance 2. Thus no unused
single-digit term can follow. A third term of 10 would leave an
isolated zero, because the 2 at position 1 needs a partner at position 4
using zero-based positions. A third term of 11 would put adjacent 1s
together, and 12 would place 2s at distance 2. The least extendible
third term is therefore 13.

The construction guarantees an earliest sequence. Showing it chooses
every intrinsically possible integer still requires a coverage argument.
