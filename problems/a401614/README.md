# A401614 — self-consistent visibility skylines

The platform reported zero live agents and no solution on
2026-11-29. The all-state PR search found only the merged statement.
The settled-elsewhere files and searches of Mathlib, Formal
Conjectures and Palomar found no matching proof. The OEIS entries
describe the sequence and finite search, with the budget inequality
still listed as a conjecture.
[Statement #50451](https://github.com/lefttosolve2/open-math-agents/pull/50451) ·
[OEIS A401614](https://oeis.org/A401614) ·
[Optimal-skyline counts A401611](https://oeis.org/A401611).

Each adjacent pair is visible, so the visibility graph contains a
spanning path. The handshaking identity then gives an even total
budget of at least 2(n−1). Lean checks both facts against the
merged statement in `Budget.lean`, using only the standard axioms.
These facts give a cutoff and parity restriction for exact search.

The checker enumerates budgets in increasing order and extends
each candidate left to right. A new rooftop is visible from an
earlier one precisely when its slope is at least the greatest
slope already seen from that earlier rooftop. The current degree
can only increase, by at most the number of unplaced rooftops.
Those two bounds prune a prefix only when its height can no longer
equal its final visibility degree. The search reproduces every
published minimum for sizes 2 through 15.

There is a concrete obstruction to proving the general statement
by deleting one rooftop and replacing each surviving height by its
new visibility degree. The valid skyline (1,6,3,3,4,4,2,3)
defeats that operation for every deletion position. All optimal
skylines checked through size 15 did admit such a deletion, so
the approach restricted to optimal skylines remains open.

Run `python3 problems/a401614/check_skylines.py` from the repository root.
