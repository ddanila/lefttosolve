# A finite certificate for large four-vessel totals

The [A383586 conjecture](https://oeis.org/A383586) specifies the last total with each listed four-vessel pouring diameter. This note treats the depth-ten tail.

Use the three fixed vessels `(1871, 3563, 3623)` and put the rest of the total into the fourth vessel. In a three-vessel auxiliary game, a move is either a legal pour between two of the three vessels or an unconditional doubling of one of them. The [exact verifier](check_tail.py) checks that the fixed triple remains positive after every auxiliary word of length at most ten, using sorted triples and memoized remaining depths. Sorted triples suffice because the move rules and the target are invariant under relabeling.

Write (m) for the initial maximum of the fixed triple and (t) for its initial sum. After (k) moves its maximum is at most (2^k m), and its sum is at most (t+(2^k-1)m). If the four-vessel total exceeds (t+(2^{10}-1)m=3{,}715{,}386), the fourth vessel therefore strictly exceeds every other vessel before each of the first ten moves. It can only act as donor, in which case the corresponding auxiliary move is an unconditional doubling. Its own entry remains positive because it was strictly greater than the amount subtracted. The auxiliary certificate keeps the other three positive. Hence every larger total has a state requiring more than ten moves.

This improves the previous general cutoff at depth ten. The interval from the proposed maximum 17,496 through this cutoff still requires an argument. The computation here is in Python and remains to be formalized.
