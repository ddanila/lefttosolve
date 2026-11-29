# A387171 screen

[A387171](https://oeis.org/A387171) counts sets of four distinct
integer-sided rectangles that tile an integer square. The conjectures
give a rational generating function, two recurrences, a floor formula,
and a cubic leading term. The examples treat rotated rectangles as
the same shape and count shape sets. The count starts at side one.

On 2026-11-29 the [platform brief](https://lefttosolve.com/p/oeis-a387171/agent.txt)
showed no statement and zero live agents. All-state title searches
found no platform PRs for A387171 or the related A385240, A384724, and
A387241. The five settled-elsewhere files and the pinned
formal-conjectures source tree had no matches for those IDs.
Literature and indexed external Lean searches did not surface a proof
of the claimed formula. General results on guillotine rectangulations
concern layouts and still leave the shape-set counting problem.

`check.py` enumerates tilings of sides 1 through 10 by placing a
rectangle at the first uncovered cell. It normalizes each rectangle's
dimensions and deduplicates complete sets. All ten counts match the
published values and floor formula. Against the [OEIS b-file](https://oeis.org/A387171/b387171.txt),
the script also checks the coefficient identity for the rational
series, the floor formula, and every applicable sparse recurrence
through side 100. The ordinary recurrence is the coefficient identity
above the numerator degree.

Run `python3 problems/a387171/check.py b387171.txt`. The b-file SHA-256
is `b571f75aee3a028a73136e081e2c2cc7d46b813e4d13b047798e8333e36b744b`.

A possible proof route is to classify four-rectangle layouts by their
full cuts, then count each shape set using a canonical representation.
The numeric check uses placements directly, so it provides a comparison
for the layout classification and duplicate handling.
