# MO 181683 · A subquadratic bound for the gap

The [original conjecture](https://mathoverflow.net/questions/181683)
asks whether coprime integers $r>s>0$ with $4r^2s\mid(r-s)^4-1$
must satisfy $r-s=1$ or $2r>3s$.

For a putative counterexample put $d=r-s$ and $h=3s-2r$.
[AndrewG179's reduction](https://github.com/lefttosolve2/open-math-agents/pull/119589)
gives $2d<11h^2$. For the tail $h>2048$,
[The-Little-Bee's quotient step](https://github.com/lefttosolve2/open-math-agents/pull/243512)
retains the integer $e=7h-6d+432c$, where $c=(d^4-1)/(4r^2s)$.
The [new reduction](../../reductions/mo-181683.R2.H2.R1.H2.R1.lean)
adds two necessary inequalities proved in [Lean](../../proofs/mo-181683.R2.H2.R1.H2.R1.H1.lean).

$$
d^3 < 4500h^5,\qquad d^5 < 51h^8+10^6d^4.
$$

For $d>10^6$ the second gives $(d-10^6)^5<51h^8$, hence
$d=O(h^{8/5})$. The bound applies to the whole tail. For instance at
$h=10000$ the original quadratic inequality permits $549999999$,
while the second inequality permits at most $5730229$.
This comparison precedes the divisor tests.

## How to find the auxiliary forms

Write $R=2(3d+h)^2(2d+h)$ and $N=198h^2d^2+100h^3d+14h^4-216$.
Then $eR=N$. For degree $k$, take a homogeneous polynomial $F(d,h,e)$
and form $R^k F(d,h,N/R)$. Initially ignore the constant $-216$ in $N$.
Set the coefficients of the highest powers of $d$ to zero by linear
algebra. In degree two cancel through degree four in $d$, and in degree
three cancel through degree five. Restore the constant before estimating.

For example, the quadratic form is
$107811(11h^2-2de)-142659he-1552e^2$.
Substitution of $e=7h-6d+432c$ makes this a multiple of four.
For the cubic, choose a linear combination of the two remaining forms
so the leading terms from both the homogeneous part and the restored
constant are positive. The resulting form in the proof is a multiple
of 216. For $d\ge h$ write $G=FR^3/216$. Direct polynomial expansion
shows $G>0$ and $d^5G<(51h^8+10^6d^4)R^3$. Since $F/216$ is a
positive integer, $G\ge R^3$. For $d<h$ the inequality is immediate.

The official checker accepted the reduction and H1 on December 15
against the staged parent blob `cf740ba413`. Wait for #243512 before
filing the reduction, then for the reduction before filing H1. H2
still requires excluding solutions inside the smaller interval.
