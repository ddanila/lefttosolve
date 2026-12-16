# A377903 — greedy digit sums without lookahead

[The record conjecture](https://oeis.org/A377903) concerns the
[decimal stream A302656](https://oeis.org/A302656). The first eleven
terms leave the digits 1 and 8 waiting. From then on one can choose
the next term before appending any of its digits.

[H1](../../proofs/oeis-a377903.R1.H1.lean) proves this for any prefix
satisfying the invariant. The queue has length L ≥ 2 and starts
with a nonzero digit. All previous terms have fewer than 10^(L−1)
digits. Let s be the integer written in the queue. The repunit with
s digits is unused and consumes the entire queue. The greedy winner
has at most s digits, so its digit sum is at most 9s. A sum reading
even one digit beyond the queue would be at least 10s.

A shorter eligible sum must leave a nonzero leading digit. For every
such sum, only its least unused representative can win. The queue
never shrinks. If the winner reaches the old length bound, it has
at least ten digits, so its digit sum is strictly shorter and the
queue grows. The new length bound then exceeds s.

[The reduction](../../reductions/oeis-a377903.R1.lean) checks the seed
and propagates this invariant. H2 still needs the infinite record
pattern for the resulting process. The shortest prefix need not win.
At term 15, sum 17 gives 89, beating 100 with sum 1. This example and
the pending suffix formulation are from @AllInStride, desk #1024698.
A possible next step is to bound the number of earlier representatives
in each class before a long run of zeros reaches the front. That would
help distinguish forced record jumps from competing prefixes.
