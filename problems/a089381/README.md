# A089381 and permanently crossing a decimal threshold

Write $P(m)=m/2$ for even $m$, and $P(m)=m+\operatorname{rev}(m)$
otherwise, as in [A089381](https://oeis.org/A089381).

Every noncycling orbit tends to infinity. Indeed, repetition anywhere
would imply eventual periodicity, and there are only finitely many
integers below each fixed bound.

## A necessary condition for escape

A noncycling orbit is eventually divisible by 11 at every step.
For a number with $d$ digits, reversal multiplies its residue modulo 11
by $(-1)^{d-1}$ since $10\equiv-1$. Hence divisibility by 11 persists
under both operations. For every sufficiently large even $d$, consider
the last term $m$ below $10^d$. It must be odd, and must have exactly
$d$ digits since shorter numbers cannot reach $10^d$ in one step.
Thus $P(m)$ is divisible by 11.

There is also a restriction for **every** sufficiently large $d$.
The crossing value $P(m)$ must be odd, since it is less than $2\cdot10^d$
and a halving would undo the crossing. Therefore the leading digit of
$m$ is even. Its sum with the odd units digit is odd and must lie in
$\{9,11,13,15,17\}$, allowing for the carry into the leading column.

## Searching for an expanding digit pattern

Suppose that every $h$ steps a fixed nonempty decimal block $B$ is
inserted between a fixed leading string and a fixed suffix. This would
give a noncycling orbit. Each single step negates the residue modulo 3,
since $10\equiv1$ and $2^{-1}\equiv-1$. After $2h$ steps the residue
is unchanged, while two copies of $B$ have been added to the digit sum.
Thus the digit sum of $B$ must be divisible by 3. If $h$ is odd, even
the seed must be divisible by 3. For an odd-length block the residue
modulo 11 repeats every two insertions, so the seed and first expansion
must both already be divisible by 11.

Run `scripts/capped.sh python3 problems/a089381/search.py` from the
repository root. The search tested 4,545,450 odd seeds with one to
three digits on each side of eight identical digits, using equal widths
and allowing leading zeros in the suffix. It examined periods up to 120
steps, stopping at a repeated state. It required the first expansion
to be at least ten times the seed, with an internal insertion after
position $i$ satisfying $L-2-d\le 2i\le L+2$ for seed length $L$ and
block length $d$. No pattern survived six insertions. This test misses
other growth patterns and does not prove that all orbits cycle.
