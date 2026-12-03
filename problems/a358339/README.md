# A358339 rook-endgame monotonicity

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/131022)
counts symmetry classes at exact distance to mate. Its monotonicity
holds at distance zero for every board size.

In checkmate the checking rook shares a rank or file with Black's king.
Orient that line horizontally. If the checked king is away from the top
and bottom ranks, the squares directly above and below it are both
available unless covered by White's king. A single legal White king
cannot cover both. Thus the checking line lies on the boundary, and we
can orient it as the bottom rank. Reflect horizontally to put the rook
to the right of Black's king.

Covering the square directly inward from Black's king forces White's
king to the second rank inward. In particular it cannot protect an
adjacent rook on the boundary, so the two boundary pieces must have
horizontal separation at least two. Away from the corner, White's king
has to cover three consecutive inward squares, forcing it to the checked
king's file. At the left corner only two inward squares need covering,
so there is one additional White-king placement. All listed placements
are legal and mate, and the orientation selects one representative per
orbit. The count is therefore
`(n-1)(n-2)/2 + (n-2) = n(n-1)/2 - 1`. Its increment is `n`.

An exact retrograde scan of the merged move rules verified strict
monotonicity for every occupied distance on boards 4 through 7 against
the preceding board. The zero-distance counts on boards 3 through 7
were 2, 5, 9, 14 and 20, and their maximum finite distances were
6, 14, 20, 24 and 28 ply. The scan starts from checkmates. It labels a
White state on the first winning continuation and a Black state only
after all replies have been labeled. A rook capture is an unresolved
reply, and stalemate has no initial label. Positions are then counted
by the lexicographic representative under the eight board symmetries.

For positive distances the effect of board extension on the minimax
distance is still open. Extension may change the legal continuations
for either player, so the geometric count at distance zero does not
give an injection at other distances. [OEIS problem](https://oeis.org/A358339)
