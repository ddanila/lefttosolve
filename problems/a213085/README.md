# A213085 and gaps between missing remainders

[OEIS A213085](https://oeis.org/A213085) asks whether every nonnegative
integer occurs as the remainder of $2^{n+2}$ modulo a positive integer $n$.
The [Lean reduction](../../reductions/oeis-a213085.R1.lean) gives an
unconditional bound on exceptions along each ray $2^v h$ with $h$ odd.

## What is proved

For $u\ge 2$ and $h!(h+W+2)+h+u+1\le 2^u$, at most $h$ exponents in
$[u,W]$ lack a witness of the form $n=2^v p$ with $p>h$ an odd prime.
For each fixed $h$ and integer $D\ge1$, this applies to $W=(u+2)^D$
for every sufficiently large $u$.

The equivalent [A212844 reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA212844.conjecture.R1.lean)
by @marcusbuffett bounds exceptions in sufficiently late intervals of
each fixed length. We use its prime witness and smoothness argument.
Write $e(v)=2^v+2-v$. By Fermat's theorem, any odd prime $p>h$ dividing
$2^{e(v)}-h$ gives the desired witness. Otherwise all prime factors are
at most $h$. Set $E=h+W+2$. The size bound makes the difference larger
than $(h!)^E$, so some odd prime $p\le h$ occurs with multiplicity at
least $E$.

Two exceptions $v<w$ cannot share that prime. Put $t=e(w)-e(v)>0$.
Then $p^E$ divides $2^t-1$, hence also $(2^{p-1})^t-1$. Lifting the
exponent bounds $E$ by the sum of the $p$-adic valuations of
$2^{p-1}-1$ and $t$. The first is less than $p$ and the second less than
$w+2$ since $t<2^{w+2}$. This contradicts $E=h+W+2$.

## What remains open

* H1 asks for an odd target once all its positive dyadic multiples occur.
* H2 asks for a degree $d$ depending on $h$ such that occurrence at
  every exponent in $(v,(v+2)^d]$ implies occurrence at $v>0$.

If H2 holds, one missing positive exponent generates a strictly increasing
chain of misses. Starting sufficiently late at $u$, the next $h$ misses
lie below or at $(u+2)^{(d+2)^h}$, contradicting the proved bound when
the starting miss is included. The bound alone still permits isolated
misses. In particular density one does not prove H2.
