# Erdős 263(i) — continuing a fixed numerical seed

The unrestricted question remains open. We can now exclude specific
classes of lifts of the [64-edge example](Interleave.md) and force a
drop for a much wider family. Neither result bounds how often a genuine
orbit can drop.

Write $X_j$ for the scaled heights starting at absolute index $n$,
$A_j=2^{2^{n+j}}$, $B_j=b_j/A_j$ and $Z_j=b_jX_j-X_{j+1}$.
Indices in this note are relative. A window requires both $B_j$ and
$X_{j+1}/X_j$ in $[7/8,9/8]$, with adjacent heights distinct, and

$$ (b_j+b_{j+1})X_{j+1}=b_j^2 X_j+X_{j+2}. $$

## Locking the lift

Use the heights and residues in [clean_contrast.json](clean_contrast.json).
Let $M=\prod_{j=1}^{64}X_j$, $s$ the CRT representative of the supplied
initial-input residues modulo these heights, and
$\delta_q=((s-A_0)\bmod M)+qM$. Fix $b_0=A_0+\delta_q$ once.
Changing $n$ creates a new experiment. No input is reselected within one.

Run `python3 locked.py` from this directory. It verifies the old certificate,
then compares two exact modular computations for every attempted extension.
The first divides out factors supported on primes of the terminal modulus
and inverts the remaining units. The second carries the full product of
the remaining divisors and applies $Z_{j+1}=b_jZ_j$ before exact division.
The code prints the endpoint residue and nearest height for each least lift.
The input test uses outward rounding on a grid of mesh $2^{-768}$ for
$B_{j+1}=B_j^2 X_j/X_{j+1}+(X_{j+2}/X_{j+1}-b_j)/A_j^2$.
The additive correction has magnitude below one mesh unit throughout
the tested band. An ambiguous boundary raises an error.

| Start | First height candidate divided by $X_{65}$ for $q=0$ | Height failures after 0 / 1 / 2 / 3 new edges | Input failures at offset 66 |
|---:|---:|---:|---:|
| 450 | 1.216656 | 11 / 3 / 1 / 1 | 0 |
| 900 | 1.223241 | 10 / 2 / 3 / 0 | 1 |
| 1800 | 1.282453 | 10 / 3 / 2 / 0 | 1 |

Each row covers $0\le q<16$ with a limit of 256 extra steps. The input
failures are $q=7,9$ respectively. Their second new edge fails the input
band. The longest valid extension is $n=450,q=3$.

There is a family exclusion here. Fix a row and any $q$ failing at zero.
All lifts with index $q'\equiv q\pmod{X_{65}}$ fail to continue this
prefix. Indeed their initial inputs agree modulo $M X_{65}$. Exact
division costs at most $X_{j+1}$ at step $j$, so the endpoint inputs
agree modulo $X_{65}$. Thus the mandatory residue
$-b_{64}^2 X_{64}\bmod X_{65}$ misses the same admissible heights.
[Locked.lean](Locked.lean) proves terminal transport (even allowing
nonunits) and that a missed band at a window endpoint excludes every
longer `FiniteTarget263.passes` test with the same key. Numerical residues
are checked in Python. This does not exhaust all lift classes.

## A drop forced by the first two heights

Let $R_j=B_j X_j$. Since $b_j>2X_{j+1}$ and $X_{j+2}<2X_{j+1}$,
$R_{j+1}\le R_j^2/X_j$. Thus $R_2\le B_0^4X_0^2/X_1$.
If $T>0$, $e\ge0$ and

$$ (1+e)B_0^4 X_0^2\le T X_1,\qquad 7\cdot2^k e>1, $$

then any window through $k+2$ has $X_i<T$ for some $2\le i\le k+2$.
Indeed while $X_j\ge T$, the inequality $(1+e)R_j\le T$ propagates
with $e$ doubled. At the endpoint this contradicts $R_j\ge7T/8$.
This is [Locked263.drop](Locked.lean).

For the fixture take $T=X_0-(X_1-X_0)/2$, $e=2^{-166}$ and $k=164$.
[The integer check](locked.py) verifies the inequality for **every**
$B_0\le1+2^{-170}$. Therefore a continuation through offset 166 must
fall below this floor somewhere in offsets 66 through 166, since the
given heights through 65 increase. This rules out keeping the start
a future minimum, even for lifts outside the table.

The global identity underlying the test uses
$c_j=(b_j X_{j+1}-X_{j+2})/(b_j^2 X_j)\in(0,1)$.
Taking logs of $R_{j+1}=R_j^2(1-c_j)/X_j$ gives

$$ \log R_0=\sum_{j=0}^{t-1}2^{-j-1}(\log X_j-\log(1-c_j))
             +2^{-t}\log R_t. $$

The last term has magnitude at most
$2^{-t}(\log X_0+(t+1)\log(8/7))$ by the bands. This yields an
infinite identity with no rate assumption. It follows from the edges,
so it supplies no independent congruence. Its use is to quantify the
future compensation required by a known prefix.

## Predecessors

For a preceding height $w$, input $a$ and $H=2^{2^{n-1}}$, write
$x=X_0,y=X_1$ and $b_0=H^2+\delta$. Then

$$ (2wa-x)^2=4wxH^2+x^2+4w(x\delta-y). $$

If $wx=s^2$, $\delta\ge2$ and $x^2+4wx\delta\le4sH$, the right side
lies strictly between $(2sH)^2$ and $(2sH+1)^2$ since $y<2x$.
This is [Locked263.squareGap](Locked.lean). All tested offsets satisfy
$x^2(1+8\delta)<H$ and $w<2x$ in the preceding band. Hence **no**
tested start can have a predecessor in the same square class, regardless
of earlier height caps. This restriction uses an actual preceding edge.
It cannot be imposed at an arbitrary first band index.

The unresolved case allows square-class changes and compensating drops.
A next test is to bound the frequency of drops forced by the deadline
at many overlapping starts, counting a shared drop only once. The present
argument gives no such bound and the selected near-dyadic offsets need
not recur under the original limit hypothesis.
