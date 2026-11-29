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
