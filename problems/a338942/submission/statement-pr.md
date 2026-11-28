Formalize A338942: greedy decimal-substring sequence

Translate Jason Yuen's December 22, 2024 conjecture from
https://oeis.org/A338942: a(n) = 100*a(n−16) for n ≥ 222.

The definitions express contiguous decimal occurrence and the least unused
positive valid successor, starting at 1. Lean uses zero-based indexing, so
the conjecture starts at index 221. The conclusion includes existence of a
sequence satisfying the greedy rule, and asserts the recurrence for every
such sequence. The header documents decimal and indexing conventions.

The local official statement checker and lint accept the file. Semantic
translation review is requested.
