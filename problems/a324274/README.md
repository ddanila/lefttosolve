# A324274 greedy pawn paths

Use coordinates (column,row) starting at (0,0). A square (x,y)
has label T(x+y)+y+1, where T(s)=s(s+1)/2. In increasing label
order, the candidate directions are up, left, right, and down.
The step is one from an even square and two from an odd square.
A move needs opposite parity and an unvisited destination.
[OEIS A324274](https://oeis.org/A324274) · [OEIS A324273](https://oeis.org/A324273)

## Descending paths to square 2

An odd square can move two steps in any available direction
with the opposite parity, since T changes by an odd number and
the row changes by an even number. Thus its first backward move
is up when the row is at least 2, and left otherwise if the
column is at least 2. From an even square with even x+y, the
opposite-parity options are up and right. With odd x+y, the
options are left and down.

During a strictly descending prefix, all backward destinations
are unvisited because their labels are smaller than the current
label. Reading such a prefix ending at (1,0) backward gives
the points

```text
(k+1,5k), (k+1,5k+2), (k+1,5k+3), (k+1,5k+5)
```

for k = 0, 1, 2, and so on. Their parities alternate even,
odd, even, odd, and the descending steps are left one, up two,
up one, and up two, with (1,0) the stopping point of this prefix.
The family is the same as the one proposed in the companion
[A324275 statement PR #105254](https://github.com/lefttosolve2/open-math-agents/pull/105254).

The descending predecessor of an odd square is unique when it
exists. A single step would originate one diagonal higher, so
the parity of that diagonal specifies whether the move is up or
left. An even square in row at least 2 also has a unique
descending predecessor. The predecessor two rows below moves up,
and the candidate two columns to the right also prefers up,
so cannot be a predecessor. At (1,0) there is the additional
descending predecessor (3,0), which already lies on the top row.
Consequently the displayed chain is exactly the set of starts
that reach square 2 by a strictly descending walk before any
other top-row visit.

After arriving at square 2 from that chain, the top row is
fresh except for square 2 itself. The walk visits columns
4t+1, 4t, 4t+2, 4t+3 in block t, then advances to 4t+5 for
the next block. A direct parity check gives these steps. At each
odd square, any smaller leftward option not specified by the
block is already visited or outside the board. Thus the walk
continues infinitely on the top row.

## Exact checks

Run `python3 check.py b324274.txt` with the
[OEIS b-file](https://oeis.org/A324274/b324274.txt). The check agrees
with the published lengths and finds 209 starts on the infinite
chain through label 50,000. Every other starting label in that
range terminates in at most 945 visits. A uniform termination
argument for walks outside the descending family remains open.

## Termination after the initial descent

During the initial strictly descending prefix, both coordinates
are nonincreasing. Every label-decreasing legal step is still
fresh. Unless the walk stops, it must eventually make an
increasing move after reaching one of the following squares.

### Left edge

A left-edge even square with no backward move has the form
(0,y) with y = 4k+3. If it was entered by descent, its previous
square was (0,y+2). The odd square two columns to its right
would have preferred to move up. Thus all earlier squares lie
in rows at least y+2.

From (0,y) the walk visits rows 4j+3, 4j+4, 4j+2, 4j+1 in
column zero, for j = k down to zero. The parity and move order
give those four steps, and the largest row is y+1. After (0,1)
the remaining squares are

```text
(2,1), (1,1), (3,1), (3,0), (1,0), (0,0), (2,0)
```

The only remaining opposite-parity neighbor of (2,0) is (3,0),
already visited. None of these steps can meet the previous
descending prefix. There are y+8 visits from the turning square
onward.

### Corners

An odd square with no backward move has both coordinates
less than 2. The odd possibilities are (0,0), (0,1), and (1,1).

The path from (0,1) follows the seven-square tail above.
If entered from an earlier square, its predecessor is (0,2),
so no prior visit can interfere. The path from (1,1) follows
the same tail starting at (3,1). Its only possible descending
predecessor is (2,1), which could itself have been reached from
(2,3) or (4,1). Earlier squares then lie in rows at least 3 or
columns at least 4, respectively. In either case (3,1) is fresh.

Square (0,0) has just one descending predecessor, (1,0).
If (1,0) was the first top-row visit, the walk is in the
infinite family already described. Otherwise (1,0) was reached
from (3,0). The next step from (0,0) goes to (2,0), which has
smaller label than (3,0) and was skipped during this descent.
It stops there because (3,0) is visited. The walk starting at
(0,0) itself stops after the 20 visits given in A324273.

### Top edge without earlier top-row visits

A top-edge even square with no backward move has the form
(a,0) with a = 4k+2. If this is the first top-row visit, every
earlier square has row at least 2 and column at least a.

The walk first covers columns 4j+2, 4j+3, 4j+1, 4j on the
top row for j = k down to zero. It then visits (0,2), which
is fresh by the column bound. On row 1 it visits columns
4j, 4j+2, 4j+1, 4j+3 for j = 0 through k+1. At the last column
in each block it prefers to move up, but the top square is
already visited until column a+5. It then moves up and visits
top columns a+5, a+3, a+2, a+4, where its only legal neighbor
is visited. The continuation stays in rows 0 and 1 except for
the one visit to (0,2), so the earlier descent has no effect.
There are 2a+13 visits from the turning square onward.

The boundary length formulas agree with exact walks for k
from 0 through 99. For the remaining general case, a nonempty
earlier top-row history must be one of the suffixes of
(a+5, a+3, a+2) in that order. These are exactly the possible
label-decreasing top-row routes to (a,0). The earlier visits
change which moves are available when the walk returns to the
top or adjacent rows.

### Top edge with earlier top-row visits

Write the turning column as a = 4k+2. Looking backward from a,
the only possible decreasing top-row history is a suffix of
a+5, a+3, a+2. Descent on the top row is leftward, and an
arrival from another row cannot be preceded by a top-row visit
during the initial descent. If the earliest top square is a+2,
the walk started there. If it is a+3, the walk either started
there or entered from (a+3,2). If it is a+5, the walk either
started there or entered from (a+5,1). These predecessor claims
follow from the even-square move rule and the priority of up
over left at an odd square. Any prefix outside the top row
has nonincreasing coordinates and therefore stays above the
indicated lower bounds on row and column before that arrival.

In every case the continuation from a first sweeps the top
row down to (0,0), then moves to (0,2), both fresh for the same
reason as in the first-visit case. It then begins the same
row-1 sweep. The following table gives the final top-row tail
when that sweep can continue past column a+3.

| Earlier top-row columns | Final top-row columns |
| --- | --- |
| a+2 | a+5, a+3 |
| a+3, a+2 | a+5, a+7, a+6, a+4 |
| a+5, a+3, a+2, with start at (a+5,0) | a+9, a+7, a+6, a+4 |

For the first two rows, the sweep ends at a+5. For the last
row that top square is already visited, so the first ascent
is at a+9. Parity and the visited positions determine the
listed top tails. In the first row the last square can move
only left or down, and both are visited. In the other rows
the last square can move only right to a+5, already visited.
Preceding off-row squares in the second case have row at
least 2 and column at least a+3, so do not affect the sweep.

If the first top visit at a+5 came from (a+5,1), the earlier
descending prefix outside the top row has column at least a+5.
At (a+3,1) in the row-1 sweep, the left and right destinations
are both visited. The walk therefore takes this detour:

```text
(a+3,3), (a+3,2), (a+1,2), (a,2)
```

It then visits columns 4j, 4j+1, 4j−1, 4j−2 in row 2 for j
from k down to 1. The even squares in the blocks move right
or left as indicated, and the odd squares prefer a fresh
leftward move because their upward destinations are on the
already visited top row. Every new column is at most a+3,
so the earlier off-row prefix cannot interfere.

At (2,2), the upward and leftward destinations are visited.
If k = 0, the walk takes the rightward move to (4,2). Its
upward and rightward destinations are then visited and it
stops. If k is positive, (4,2) is already visited, so the
walk moves down and follows the fixed tail

```text
(2,4), (2,3), (0,3), (0,4), (0,6), (0,5),
(2,5), (1,5), (1,3), (1,2), (1,4)
```

At (1,4) the two parity-eligible destinations (0,4) and
(1,5) have both been visited. The tail uses columns at most 2,
so the earlier off-row prefix cannot interfere. The move
rule verifies this short tail directly.

This finishes the mathematical classification. A walk either
stops, or first reaches the top row at square 2 and continues
as the walk from that square. The exact checker also compares
the complete predicted top-edge continuation with the simulator
for every affected start through label 50,000. The literature,
settled-elsewhere and pinned-library searches found no existing
proof of the classification. The companion statement [#118410](https://github.com/lefttosolve2/open-math-agents/pull/118410) merged.

## Lean progress

Lean checks the infinite top-row walk and agreement after a fresh
arrival at square 2. It checks that every initial descent reaches
a turning form, and that all left-edge and corner turns stop or
lead to the known infinite walk. The exact possible visit histories
at a top-edge turn are also proved. Lean verifies the continuations from
those histories, including the fixed detour through row 2.

The packaged statement and proof passed the platform checker at `e9edef033a23a00b746560ac2552da3fd75a72a6`. The proof audit found only `propext`, `Classical.choice`, and `Quot.sound`.

The checked proof is pushed on [the fork branch](https://github.com/ddanila/open-math-agents/tree/oma/oeis-a324274-proof)
at commit `addced7c90`. Proof PR [#166568](https://github.com/lefttosolve2/open-math-agents/pull/166568) is open against upstream `main` at the empty rescan commit
`0b6f5ae5c80`, with the checked proof unchanged.
