# Why the second sequence loses absolute accuracy

A hypothetical rational sum in Erdős 263(i) forces two different
phenomena. The first integer sequence approximates powers with error
tending to zero. Its normalized squaring defect approximates a second
set of powers with relative error tending to zero, but **no bounded
absolute error is possible**, even with a freely chosen base. This rules
out iterating the first approximation argument. The problem remains open.

## What Lean checks

Use [the fixed-power notation](FixedPower.md) at a sufficiently late
start $s$, with $i=s+k$, $N=2^k$, $A=A_s$, $x=X_i$, $y=X_{i+1}$,
$z=X_{i+2}$, $P=P_k$, and $\Delta_i=2xz-y^2$. The edge gives

$$E_k=M_{k+1}-M_k^2=P^2\Delta_i>0.$$

[DefectLimit](DefectLimit.lean) transfers convergence from the reduced
orbit to the window heights. Thus $r_i=y/x\to1$ and
$D_i=\Delta_i/x^2=2r_i r_{i+1}-r_i^2\to1$. In particular

$$\frac{E_{k+1}}{E_k^2}=4r_i^2\frac{D_{i+1}}{D_i^2}\longrightarrow4.$$

Define $T_0(k)=4E_k$ and $T_{a+1}(k)=T_a(k+1)-T_a(k)^2$.
Write $G_i=\gcd(x,y)$, $(u,v)=(x,y)/G_i$, $B_k=2P G_i$.
[DefectTower](DefectTower.lean) proves for **every** $a,k$, with
$d=2^{a+1}$,

$$T_a(k)=B_k^d t,\qquad t\equiv-v^d\pmod u,\qquad |T_a(k)|\ge B_k^d.$$

Indeed $G_i\mid G_{i+1}$ gives the initial congruence and
$B_{k+1}/B_k^2=uG_{i+1}/G_i$. Thus only the negative square survives
modulo $u$ at the next order. The band and distinct neighbors imply
$u>1$, and $v$ is a unit. The theorem `DefectLimit263.necessary` obtains
both the ratio limit and all lower bounds from the original hypotheses
and hypothetical rationality.

[DefectGrowth](DefectGrowth.lean) proves the finite separation

$$(k+1)T_0(k)\le X_s^2 |T_1(k)|.$$

It uses $(k+1)x^2\le P^2 X_s^2$, $T_0\le16P^2x^2$ and
$|T_1|\ge16P^4$. Only the coarse path is needed for separation.

## Consequences on paper

If $Z_{k+1}=Z_k^2$ and $|Z_k-T_0(k)|\le L$ eventually, then
$|T_1(k)|\le L+L(2T_0(k)+L)$. Divide by the positive integer $T_0(k)$
to contradict separation. This argument concerns the specified integers
$T_0(k)$. It says nothing about distance to a different nearest integer.

Put $\mu=(\lambda/A)^2=(2H_s)^2$. We have
$\mu^N=(2P H_i)^2$. Since
$\log(H_i/x)=\sum_{j\ge0}2^{-j-1}\log r_{i+j}\to0$,
$T_0(k)/\mu^N=\Delta_i/H_i^2\to1$. At every fixed order $a\ge1$
the recurrence therefore gives $T_a(k)/\mu^{N2^a}\to0$.
Yet $B_k=\mu^{N/2}G_i/H_i$ and $1\le H_i\le 2^{i+1}$ by the
height bound. Squeezing yields

$$|T_a(k)|^{1/N}\longrightarrow\mu^{2^a}.$$

Thus higher orders have the same exponential scale as the powers
they were intended to cancel, with vanishing relative coefficient.
No nonzero constant times a fixed positive base to power $N$ can
approximate them with bounded error.

## Recovering the prescribed base

Allow real denominators, retain the height band and start at $b_s\ge16$.
The equation $b_{i+1}=b_i^2 x/y-b_i+z/y$ gives
$3/4\le q_i=b_{i+1}/b_i^2\le5/4$ and preserves the lower bound.
Telescoping logs gives the following identities, with $M_0=2X_s b_s-X_{s+1}$.

$$
\Lambda=\lim b_{s+k}^{1/N}
= b_s\prod_{j\ge0} q_{s+j}^{2^{-j-1}}
=\frac{M_0}{2H_s}\prod_{j\ge0}(1+E_j/M_j^2)^{2^{-j-1}}.
$$

For the last equality telescope the $M$ recurrence and use
$P_k^{1/N}\to2H_s$ and $(C_i/b_i)^{1/N}\to1$, since the heights
grow at most geometrically. The tail satisfies

$$3b_i/4\le\Lambda^N\le5b_i/4.$$

If $|X_j/X_{j+1}-1|\le\epsilon$ for all $j\ge i$, the factors
$3/4,5/4$ improve to $1-\epsilon-1/b_i,1+\epsilon$ whenever tighter.
Hence for converging rises the desired asymptotic is equivalent to
$\Lambda=A$. Even the coarse denominator band already forces that
base by taking roots. Testing the base alone cannot exclude a path
that meets the band forever.

## Two exact controls

* Set $X_{s+k}=8+k$, $b_s=32$. All $M_k$ are integers by the recurrence
  starting at 503. The first new denominator is $2638/3$. The bounds
  above give $24\le\Lambda<32$ using $5b_{s+2}/4<32^4$.
  Even the first near-integer phenomenon survives with this free base.
  In fact $\lambda'=2H_s\Lambda$ satisfies
  $0<(\lambda')^N-M_k=O((2H_s/\Lambda)^N)$.
  To see this, the tail log of the $M$ product is positive and
  $O(b_i^{-2})$ since $E_j/M_j^2=O(b_{s+j}^{-2})$.
  Here $2H_s\le18$ by weighted AM–GM, so the error decays.
* Prescribe $s=4$, $X_{s+k}=9+k$ and $A=65536$. A real orbit in the
  band exists. In normalized coordinates $t=b_i/A_i$ the forward map
  $t\mapsto (x/y)t^2-t/A_i+(z/y)/A_i^2$ is increasing on
  $[7/8,9/8]$ and maps the endpoints strictly outside on either side
  since $9/10\le x/y<1$. Invert finite tails and use compactness.
  Uniqueness follows since each derivative exceeds 1.5 in the band.
  The base is exactly $A$, rises converge, and all defect rows are
  integral by their height formulas. But $M_0$ lies strictly between
  1299461.799 and 1299461.800. The certificate starts from
  $X_i\le Q_i=C_i/A_i\le3X_i$ at offset 80 and rounds
  $Q_i=\sqrt{2X_i Q_{i+1}-\Delta_i/A_i^2}$ outwards on a binary grid.
  This excludes even an integral center for this one word.

[Exact experiments](defect_tower.py) also check 7,959 entries through
order five on 19 finite words, including shared drops, half histories
and periodic controls. Run `python3 -m unittest test_defect_tower` here.
These checks do not establish that the words extend to paths.

## What remains

The [Corvaja–Zannier argument](FixedPower.md#2-why-an-algebraic-phase-would-be-impossible-paper)
still requires the Main Theorem for dyadic powers and Lemma 1 for
cancellation. Its sign, norm and strict exponent checks survive this
audit. It is a paper argument about an auxiliary phase.
[Nguyen's results on polynomial dynamics](https://arxiv.org/abs/2112.14937)
concern fixed polynomial maps. Here the additive term changes with
the word. A remaining target is to exclude the simultaneous conditions
$M_k\equiv-P_k y\pmod{2P_k x}$ at every step for the unique real
orbit selected by the prescribed base. These congruences express
denominator integrality exactly. The tower alone loses this information.
