# Switching strides and simultaneous oscillations

**Erdős 263(i) remains open.** Continue with the [fixed prefix and
critical-order notation](Critical.md). In particular $C_j$ is the product
of preceding denominators divided by their LCM, $Z_j=P_j/b_j$ and
$X_j=qZ_j+R_j$ under rationality. The same origin and $q$ apply to every
progression. Define

$$S_{s,n}(j)=(1-E^s)^{2n} Z_j,\qquad J_n=[n,52n+35].$$

The main Lean theorem [alternatives](StrideExcursions.lean) gives three
possibilities under rationality, which can overlap.

1. Some fixed positive-order stride-2 difference of $X$ vanishes on a tail.
2. The same holds with stride 3.
3. For some fixed positive integer $k$ and arbitrarily large $n$, at
   **every** $m$ with $34n\le37m$ and $m\le n$, both strides $s=2,3$
   have witnesses $i,j\in J_m$ in a common residue class modulo $s$ with
   $$kS_{s,m}(i)\le-C_i,\qquad kS_{s,m}(j)\ge C_j.$$

The witnesses may differ across strides and scales. The last case
forces at least $\lfloor 3n/37\rfloor+1$ consecutive scales. The
formal statement permits $k=0$, which cannot witness these inequalities
since $C_i>0$. By Newton interpolation the first two alternatives are
polynomial tails on individual residue classes, with a common degree
bound. Lean uses vanishing differences throughout.

## How the switching proof works

Call a stride good at $(k,n)$ if on each residue class in $J_n$
either $kS_{s,n}>-C$ everywhere or $kS_{s,n}<C$ everywhere.
Each residue can choose its own side. [StrideSwitch](StrideSwitch.lean)
defines three conditions.

* **Switching** requires for each $k$ that at least one stride is good
  at every sufficiently large scale.
* **Covered** allows for each sufficiently large $n$ a successful
  $m$ in $[34n/37,n]$. Switching implies this. Failing this condition
  gives alternative 3 by negation.
* **Returns** for stride $s$ requires for each $k$ infinitely many
  successful scales for that stride.

Take $k=2q$. The [earlier signed estimate](Critical.md) transfers the
chosen side to a weak sign of $\Delta_s^{2n}X$, where $\Delta_s=E^s-1$.
Indeed the remainder is in $(0,1/2)$ and any nonzero height difference
has magnitude at least $G_j\ge C_j$. For large $n$, $16n\le A_j$
on the window. Heights on $[n,64n]$ are below $2^n$ by the ratio limit.

Apply the width-eight averaging proof to $t\mapsto X_{i+st}$,
with $i=j-7ns$. The coefficient of the central shift is at least
$8^n$, whereas the absolute value of the wider difference is strictly
less than $4^n2^n$. Thus the central difference is zero wherever
$i\ge n$ and $j+7ns\le52n+35$ with $j+9ns\le64n$.
In particular, for both candidate strides the proof covers

$$22n\le j\le25n+35+2n(6-s).$$

[StrideOperators](StrideOperators.lean) telescopes
$\Delta_6=\sum_{a=0}^{6/s-1} E^{as}\Delta_s$.
Each order costs $6-s$ positions, so $\Delta_6^{2n}X$ vanishes on
$[22n,25n+35]$, including the originally targeted $[24n,24n+35]$.

With a good earlier scale $m$, raising the order from $2m$ to $2n$
costs $12(n-m)$ positions. The inequality
$22n+35+12(n-m)\le25m+35$ is precisely $34n\le37m$.
Consequently we get zeros on $[22n,22n+35]$ at every late scale.
The next interval starts 22 positions later. The overlap covers the
two stride-6 steps needed for propagation by strong induction. This
gives a fixed stride-6 recurrence.

For any stride returning infinitely often at $2q$, choose one late
zero interval of length at least six times the fixed recurrence order.
The operators commute, so this interval propagates forever under
the stride-6 recurrence. At least one stride returns at $2q$.
If both return, the identity $\Delta_1=\Delta_3-E\Delta_2$ yields a
single polynomial tail by induction on the two annihilating orders.
This last conclusion uses coverage as well as returns.

## Arithmetic consequences

[StrideArithmetic](StrideArithmetic.lean) needs only **SparseCover**.
For every $k$, each sufficiently late position $j$ must lie in some
$[22n,31n+35]$ with a good stride at $(k,n)$. Covered implies this by
taking the target scale $\lfloor j/22\rfloor$. No fixed recurrence is
required for the following argument.

If a modulus divides every height strictly after $j$, the vanishing
difference at $j$ forces it to divide $X_j$ too. By backward induction
all $G_i$ divide one fixed positive height, bounding $C_i$. Hence
SparseCover and unbounded repetition prove irrationality. In ordinary
terms, $C_{i+1}/C_i=\gcd(b_i,\mathrm{lcm}_{t<i}b_t)$, so infinitely
many repeated prime occurrences suffice.

A local consequence requires no coverage assumption. If $p\mid P_j$,
$p\nmid X_j$, $p\mid X_{j+1}$, every sufficiently late scale with
$22n\le j\le31n+35$ fails **both** tests at $2q$. All later heights
vanish modulo $p$ by persistence. This applies when a fresh prime
$p\nmid qP_h$ dividing $b_h$ first recurs at $b_j$. The origin equation
gives $X_{h+1}\equiv-qP_h\ne0$ and multiplication by units until $j$.

[StrideRoot](StrideRoot.lean) gives arbitrarily large prefix primes
avoiding every subsequent height under SparseCover. Bounded repetition
forces arbitrarily many distinct prefix primes by the existing support
count. Any late zero modulo a sufficiently large one would propagate
forward, then backward to the fixed positive height. Thus for any
$m\ge0$, $s,v,D>0$ and integral $u$ it is impossible to have

$$vk-u\mid D X_{m+sk}\quad\text{for all sufficiently large }k.$$

Choose an avoiding prime larger than $v+D$ and solve $vk=u$ modulo it.
After clearing denominators this excludes a rational root in even one
residue polynomial, including every nonconstant affine phase. It does
not exclude arbitrary irreducible phases of higher degree.

### A test that still applies to coprime inputs

[StridePeriod](StridePeriod.lean) defines a condition solely on $b$.
For some $M$, for all $i\ge M$, all primes $p>M$ dividing $P_i$
and every $a\ge1$, put $d=sp^a$. Then

$$b_{i+d}\equiv b_i\pmod p,\qquad
  \prod_{t=i}^{i+d-1}b_t\equiv1\pmod p.$$

A fixed stride-$s$ height recurrence forces these two identities.
In characteristic $p$, its order can be raised to $p^a$ for large $p$,
and the prime-power operator collapses to two endpoints. A retained
prime cannot annihilate the starting height, since the recurrence
would propagate that zero back to a fixed nonzero height smaller than
$p$. Now cancel the height using the exact prefix transport equation.

Consequently, violation for **both** $s=2,3$ proves irrationality
under Covered, or equivalently when alternative 3 fails. The violations
can use different primes. Under Covered and both Returns conditions,
a violation for $s=1$ suffices. These are necessary tests. They do
not force a violation for every coprime trajectory.

## Separation example on actual inputs

Here is a paper construction. Take $F_i=(i+2)^4+(-1)^i$ and use the
[logarithmic rounding method](FiveRoutes.md), with
$g_i=\sum_{j\ge0}2^{-j-1}\log(F_{i+j+1}/F_{i+j})$. For late $i$
choose $b_i$ within $\lceil\sqrt{A_i}\rceil$ above $A_i e^{g_i}$,
coprime to all previous inputs. Set initial inputs to one. Then
$C_i=1$, $A_i/b_i\to1$ and $Z_i=K F_i(1+O(A_i^{-1/2}))$, $K>0$.
This follows by summing the rounding errors in the logarithms of
$Z_{i+1}/Z_i=b_i^2/b_{i+1}$ from $i$ onward.

At infinitely many disjoint stages choose a prime $p\ge5$ of $b_h$
and set $i=h+1$. When choosing $b_{i+2p}$ and $b_{i+3p}$, also forbid
the single residue $b_i$ modulo $p$. Begin the next stage after these
two positions. This is feasible because the number $r$ of distinct
earlier primes satisfies $r!\le P_j\le A_j^2$ eventually, so
$r=o(\log A_j)$. Inclusion-exclusion in an interval of length $L$
leaves at least $L2^{-r}-2^{r+1}$ choices. Each prime excludes one
class, except the designated prime which excludes two and is at least
five. Pairwise coprimality makes the chosen primes unbounded.

For stride 2 the order-$2n$ operator annihilates both components for
$n\ge3$. Over the entire window the rounding error is bounded by
$O(4^n n^4/\sqrt{A_n})=o(1)$. Thus Switching holds. For strides 1
and 3 the alternating term produces both signs of magnitude
$K4^n+o(1)$ on every residue. In particular the unit-stride quiet
condition fails. Both tested input periods fail by construction,
giving irrationality via the new criterion. This separates these
specific hypotheses without asserting novelty against every previous
criterion.

## Finite controls and the remaining gap

Run `python3 -m unittest test_stride_switch` or set
`ERDOS263_LONG=1` for the 8,192-edge alternating replay. The
[tests](test_stride_switch.py) include 291 stride comparisons over 21
exact origins, different signs per residue, periodic perturbations,
a switch across a large gap, geometric residues and modular controls.
A constant plus a period-6 pattern can be killed by stride 6 while
both smaller strides fail. This explains why the return argument
matters. A switch on disjoint windows says nothing about the intervening
scales.

There is also a finite arithmetic obstruction to an unconditional
local sign argument. Repeat the height word $(353,349,353,337,349)$.
Both strides act transitively on its five phases. Every positive-order
difference has mean zero and is nonzero as a vector, since a periodic
sequence annihilated by a positive power of a transitive difference
would be constant. Each tested residue thus sees both signs.
The [CRT replay](moving_phase.py) checks the integer edges and
normalized bounds at starting index 15 for $58n+36$ heights with
$n=4,8,16$. The differences use offsets relative to that start.
These are finite controls with a fixed tolerance. They do not form
one infinite solution, and a fixed nonconstant periodic word cannot
have consecutive ratios tending to one.

The open issue is whether the same infinite prefix can sustain
simultaneous excursions over the runs in alternative 3. Finite tests
suggest requiring a growing interval of scales at one fixed origin
together with shrinking ratio errors. In the other branches the
remaining task is excluding root-free polynomial phases and ordinary
polynomial tails of unbounded degree.
