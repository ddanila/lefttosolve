# The Snake and the Hunter on square grids

The [Left to Solve question](https://lefttosolve.com/p/snake-hunter-quadratic-growth)
asks for a quadratic lower bound in the [MathOverflow game](https://mathoverflow.net/questions/244949).
The snake chooses an initial edge. The hunter moves next and the players alternate
extending either end of the path, always to an unused neighbor. Both arguments
below concern particular strategies. The general question is open.

## A sufficient position for a quadratic finish

Write D(t) for the vertices with x + y = t, with coordinates starting at 0.
Suppose 1 ≤ t < n, the only movable endpoint is (0,t), the hunter is to move,
every on-board point of D(t+1) is occupied, and all points with x + y ≤ t
except (0,t) are fresh. Then the snake can force at least t²/2 more edges.

At (i,t−i), for i from 0 to t−1, the hunter must play (i,t−1−i).
Both neighbors on D(t+1) are occupied or off the board. The other
neighbor on D(t−1) was just used or is off the board. For i < t−1 the snake
plays (i+1,t−1−i). At the final hunter move, the snake plays (t−2,0)
if t ≥ 2. That costs 2t edges and fills D(t−1). Interchanging coordinates
gives the same position for t−2. Stop counting at 0. For t = 1 the snake
finishes at (1,0) after the hunter plays (0,0). The additional edges total
t(t+2)/2 for even t and (t+1)²/2 for odd t.

The missing step is forcing such a position at scale t proportional to n.
In particular, reaching the corner of an empty triangle with the wrong
player to move does not start this induction. The other endpoint matters
because an opponent with an alternative can skip a forced move.

## Why a fixed ring pairing fails

For n = 2r ≥ 4, split the board into concentric square rings. Traverse each
ring counterclockwise, starting east along its bottom edge with y increasing
upward. Pair each black point (even coordinate sum) with the white point
immediately following it. Start with the pair ending at (r−1,r). Consider the
rule of answering the hunter at the same end with the mate of the new point.

The hunter can finish in 3n−1 edges. The following table describes the entire
path in order, reading black then white in each row and repeating the row
for each indicated i. After the starting pair the hunter always appends
the next black vertex. The snake's reply is then prescribed.

| i in order | Black | White |
| --- | --- | --- |
| once | (r,r) | (r−1,r) |
| r−2 down to 0 | (i,i+2) | (i,i+1) |
| 1 through r−1 | (i,i) | (i+1,i) |
| once | (r+1,r−1) | (r+1,r) |
| once | (r+1,r+1) | (r,r+1) |
| once | (r−1,r+1) | (r−2,r+1) |
| r−3 down to 0 | (i,i+4) | (i,i+3) |

The final range is empty for r = 2. Each horizontal or vertical pair follows
its own ring. The distinct white vertices give distinct dominoes, and each
white vertex except the last is a unit step from the next black one. All four
neighbors of (r,r) occur. The final white vertex (0,3) has neighbors (0,2),
(1,3) and, when on the board, (0,4). All occur as black vertices. Neither
end can extend. The path has 3r pairs. This also covers the other central
starting pair by a half turn.

Checked the coordinates, adjacency, matching, absence of repetitions and
terminal neighborhoods for all even sizes 4 through 36. Neither argument
above is a submitted proof of the site problem.
