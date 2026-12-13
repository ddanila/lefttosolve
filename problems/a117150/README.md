# A117150 · Parity words and short cycles

The [forward permutation](https://oeis.org/A094077) is denoted by $T$.
The merged reduction and bijectivity proof for [A117150](https://oeis.org/A117150)
make the remaining question equivalent to whether 4 ever returns under $T$.
The Beatty description appears in the OEIS comments and desk note #558662.

**Results.** Every prescribed word of $k$ successive input parities has
natural density $2^{-k}$. Moreover, among $1\le x\le N$, only $o(N)$
starting values have a positive return time at most $\log_2 N$.
For the specific start 4, a separate rigorous calculation excludes
all return times through one million. The infinite orbit question is open.

## Coordinates

Put $a=1/\sqrt2$. Then $T(2j-1)=\lfloor 2aj\rfloor$ and
$T(2j)=2j+\lfloor 2aj\rfloor$. Indeed the two increasing lists partition
the positive integers by Beatty's theorem, since their slopes have
reciprocal sum one. At each odd step all unused terms of the second
list exceed the next term of the first, which therefore is the greedy choice.

Track $y=\lfloor ax\rfloor$ and $f=ax-y$. Direct substitution gives

| input | next $x$ | next $y$ | next $f$ |
|---|---|---|---|
| even | $x+y$ | $y+x/2$ | $(1-a)f$ |
| odd | $y+c$ | $(x-1)/2$ | $1/2-af+ac$ |

Here $c=\lfloor f+a\rfloor$. In the odd row the last entry lies
in $[0,1)$ on each side of the threshold $1-a$.

## Exact coding

Fix an even length $k=2j$ and a parity word. In the fractional
coordinate each prescribed branch is injective on $[0,1)$, including
the odd branch whose two pieces have disjoint images. Consequently
each successive carry threshold cuts the original interval at most
once. Partition it into at most $k+1$ intervals with fixed carries,
assigning boundary points by the floor rule (or treating them separately).
For actual positive integer inputs the threshold cannot be attained,
since $a(x+1)$ is irrational.

On each interval exactly one residue pair $(x,y)$ modulo $2^j$
produces the word. To see this, formally let $x,y$ be independent
integers with the fractional input fixed. The first parity fixes
$x$ modulo two and the second fixes $y$ modulo two by the table.
For changes $(2u,2v)$ to this pair, the change after two steps is
$2M_2M_1(u,v)^t$ where each matrix is one of
$$
M_E=\begin{pmatrix}1&1\\1/2&1\end{pmatrix},\qquad
M_O=\begin{pmatrix}0&1\\1/2&0\end{pmatrix}.
$$
Each product $2M_2M_1$ is integral with determinant $\pm1$.
Thus every required residue pair for the remaining word modulo
$2^{j-1}$ lifts uniquely, proving the assertion by induction.

For $L=2^j$ and $x=r+Lt$, the quantity $ax/L$ modulo one is
equidistributed as $t$ varies by irrational rotation. The conditions
$y\equiv s\pmod L$ and $f\in I$ restrict it to $(s+I)/L$.
Hence the contribution is $|I|/L^2$. Summing gives $2^{-k}$.
Odd lengths follow by adding both possible one-letter extensions.

## A uniform estimate for growing lengths

For a fixed interval and residue pair, two distinct inputs differ by
$Lh$ with $h>0$ after ordering. Then $|ah-b|<1/L$ for an integer
$b$ from the difference of the two $y$ coordinates. Since
$|h^2-2b^2|\ge1$, rationalization gives $|ah-b|\ge1/(6h)$.
Thus the inputs are spaced by at least $L^2/6$. Each word occurs
at most $(k+1)(1+6N/2^k)$ times up to $N$. Odd lengths obey the
same estimate up to an absolute factor by extension.

Take $K=\lfloor\log_2 N\rfloor$. For any $K/2\le k\le K$, the
number of binary words with fewer than $0.45k$ even letters is at most
$2^k\exp(-k/200)$ by the binomial tail bound. The spacing estimate
and a union bound over these lengths give $o(N)$ exceptional starts.

Discard also $x<N^{0.9}$. Iterating $T(x)\ge ax-1$ gives
$T^i(x)\ge a^i x-1/(1-a)\ge N^{0.4}-1/(1-a)$ for $i\le K$.
The log growth at each step therefore differs from the log of its
slope by $O(N^{-0.4})$. Every retained prefix of length $k$ in
the indicated range has mean log growth at least
$$
0.45\log(1+a)+0.55\log a-O(N^{-0.4})>0
$$
for large $N$. A return time at most $K$ has a multiple in
$[K/2,K]$, contradicting strict growth at that length.

## Check of the fixed start

Run `scripts/capped.sh python3 problems/a117150/orbit.py`. The script
encloses $a$ and $f$ in integer intervals scaled by $2^{96}$, rounds
outwards at each step and aborts on an ambiguous carry. Integer square
roots independently check the fractional enclosure for the first 2000
steps and every 100000 steps thereafter. The run from 4 had 499936
even branches in 1000000 steps and ended at a 135697-bit integer.

The density estimate does not control exceptional starts individually.
A proof still needs an orbit-specific restriction on the parity words of 4.
