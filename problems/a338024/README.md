# A338024 · A lower bound for four cyclic pegs

Let $D_n$ be the minimum cost of moving a tower of $n$ disks from peg 0
to peg 1. Moves go forward by one modulo four. Write $f_n$ for the
[OEIS prediction](https://oeis.org/A338024). **For all $n\ge15$,
$D_n\ge0.919 f_n$.** The certificate also gives 822 moves for ten
disks, up from 670 with the earlier bound. The prediction is 894.

More precisely, $D_n\ge B_n$ for every $n\ge0$, where

$$
(B_0,\ldots,B_{11})=(0,1,6,15,28,53,92,167,280,481,822,1399),
$$

$$
B_n=B_{n-1}+B_{n-2}+B_{n-3}-2B_{n-5}\quad(n\ge12).
$$

Every disk advances once modulo four, so round up to the next integer
congruent to $n$ modulo four if necessary.

To check the ratio, put $g_n=1000B_n-919f_n$. Both sequences have the
same recurrence from index 12. Hence $h_n=g_n-g_{n-2}$ satisfies
$h_n=h_{n-1}+2h_{n-3}$ there. Direct checks give $g_{15},g_{16}\ge0$
and $h_{16},h_{17},h_{18}\ge0$. The latter three propagate by induction,
so the gap stays nonnegative on both parities.

The [upstream upper construction](https://github.com/lefttosolve2/open-math-agents/blob/7afe19557ab18c6eafc02c2c26b9274649dfb533/proofs/oeis-a338024.R1.H2.lean)
attains the predicted lengths for large towers. The missing lower bound
in R1.H3 asks for the exact lengths. This certificate is independent
research, checked in Python only.

## Projecting a walk

Letter $x$ requires all disks to lie on the two pegs $x,x+1$ at a
checkpoint. A walk realizes a word if it visits its checkpoints in
order at nondecreasing times. Consecutive repetitions can be deleted.
S and E mark the initial and final towers.

At each checkpoint record the largest disk's peg. Between successive
recorded pegs $p,q$, including the endpoints, this disk makes at least
$d=(q-p)\bmod 4$ moves. For the first $d$ moves append the letters
$p+2,\ldots,p+d+1$ modulo four to an output word. Just before each move,
all smaller disks must avoid its source and destination, exactly the
condition of that letter. Append the original checkpoint letter next.
The walk on the smaller disks realizes this output, even if the largest
disk made extra full turns. Suppress consecutive duplicates again.

## Finite certificate

For each word $w$, read from S through E. Each letter after S contributes
a weight indexed by that letter and up to four preceding symbols. If the
key contains neither endpoint, rotate all its digits so the first becomes
zero. Call a word admissible if all its keys occur in
[weights.txt](weights.txt). The empty word is admissible. The verifier
checks closure under projection as follows.

Enumerate reachable pairs of input and output suffixes together with
the current peg of the largest disk. Try each input letter with a listed
key and each legal checkpoint peg. Discard edges whose destination cannot
reach the terminal, since no complete projection uses them. Check that
every emitted key on every remaining edge is listed. This gives a closed
set of 56 keys with 1,835 transitions.

Let $W_n(w)$ be the sum of column $n$ over the keys of $w$, divided by
16. Use zero for column zero and extend each row from column 12 by the
recurrence for $B$. In particular $W_n(\varnothing)=B_n$ by row SE.

For a projection $w\to v$ let $m$ be the sum of the distances $d$.
Define the slack

$$
L_n=m+W_{n-1}(v)-W_n(w).
$$

The verifier checks $L_n\ge0$ for $1\le n\le8$ and
$L_n-L_{n-2}\ge0$ for $9\le n\le12$. For $n\ge13$ these differences
obey the positive cubic recurrence above, since both columns $n$ and
$n-1$ now satisfy the five-term relation. Thus $L_n\ge0$ for all
positive $n$.

Induct on the disk count to show that any walk realizing an admissible
word costs at least $W_n(w)$. The zero-disk bound is zero. Otherwise the
largest disk pays at least $m$ and the remaining disks pay at least
$W_{n-1}(v)$ by induction. Apply the result to the empty word.

## Reproduction

Run `python3 problems/a338024/check.py` from the repository root.
The weights were found by linear programming. Verification needs only
standard Python integers. The graph remembers the two suffixes and
the largest disk's peg. Each edge reads one letter, tries each allowed
next peg and emits the corresponding output. For each inequality assign
edges the right side minus the left, scaled by 16. A zero-cost edge
returns the terminal to the start. The verifier finds vertex potentials
whose increase on each edge is at most that edge's cost. Summing around
any complete walk proves nonnegative total cost. No bound on word length
is needed.
