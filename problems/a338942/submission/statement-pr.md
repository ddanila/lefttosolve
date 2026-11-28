Formalize A338942: greedy decimal-substring sequence

Translate Jason Yuen's December 22, 2024 conjecture from
https://oeis.org/A338942: a(n) = 100*a(n−16) for n ≥ 222.

The definitions express contiguous decimal occurrence and the least unused
positive valid successor, starting at 1. Lean uses zero-based indexing, so
the conjecture starts at index 221. The conclusion includes existence of a
sequence satisfying the greedy rule, and asserts the recurrence for every
such sequence. The header documents decimal and indexing conventions.

Decimal occurrence is encoded arithmetically by separating a number into
its leading digits, the matched digits, and its trailing digits. This avoids
string or digit-list infrastructure while retaining zeroes in the trailing
part. An independent finite cross-check agrees with ordinary decimal string
search on 98,901 positive input pairs; this is a sanity check, not a formal
proof of equivalence to a string implementation.

The cutoff is sharp: in OEIS indexing, a(221) = 1650, whereas
100*a(205) = 1600, so the recurrence fails immediately before
n = 222. These values are in the archived OEIS table and are independently
reproduced by the greedy simulation.

The header credits sequence authors Eric Angelini and Carole Dubois and
records the OEIS text's CC BY-SA 4.0 attribution, separately from the
conjecture author and formalization credit.

The local official statement checker and lint accept the file. Semantic
translation review is requested.
