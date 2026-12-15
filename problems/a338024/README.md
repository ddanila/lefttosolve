# A338024 · A lower bound for four cyclic pegs

Let $D_n$ be the minimum cost of moving a tower of $n$ disks from peg 0
to peg 1. Moves go forward by one modulo four. Define

$$
(b_1,\ldots,b_6)=(4,20,36,31,84,148),\qquad
b_j=b_{j-1}+2b_{j-3}\quad(j\ge7).
$$

Then **$4D_n\ge\sum_{j=1}^n b_j$**. Also $D_n\equiv n\pmod4$,
since every disk advances once modulo four. For ten disks these bounds
give 670 moves. The [OEIS recurrence](https://oeis.org/A338024) predicts 894.

The lower bound has the predicted exponential growth rate. For the positive
root $r>1$ of $r^3=r^2+2$, each $b_j/r^j$ from the seventh onward is a
convex combination of two previous ratios. Thus the ratios stay between
positive constants. The predicted generating function has denominator
$(1-x^2)(1-x-2x^3)$, with simple smallest-modulus root $1/r$.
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
zero. Sum column $j$ of [weights.txt](weights.txt) over these keys and
divide by 1584 to obtain $W_j(w)$. For $j\ge7$ extend the columns by
the same recurrence as $b_j$. The empty checkpoint word has key SE,
so $W_j(\varnothing)=b_j/4$.

For every projection from $w$ to $v$ let $m$ be the sum of the distances
$d$ above. The certificate gives

$$
W_1(w)\le m,\qquad W_{j+1}(w)\le W_j(v)\quad(1\le j\le6).
$$

All later inequalities follow by adding the previous inequality and twice
the one three indices back. Induct on the number of disks. For zero disks
the empty sum suffices. For $n>0$ the largest disk pays at least $W_1(w)$,
and by induction the remaining moves pay at least the sum of
$W_1(v),\ldots,W_{n-1}(v)$. Together they pay at least
$\sum_{j=1}^n W_j(w)$. Apply this to the empty word.

## Reproduction

Run `python3 problems/a338024/check.py` from the repository root.
The weights were found by linear programming. Verification needs only
standard Python integers. The graph remembers the two suffixes and
the largest disk's peg. Each edge reads one letter, tries each allowed
next peg and emits the corresponding output. For each inequality assign
edges the right side minus the left, scaled by 1584. A zero-cost edge
returns the terminal to the start. The verifier finds vertex potentials
whose increase on each edge is at most that edge's cost. Summing around
any complete walk proves nonnegative total cost. No bound on word length
is needed.
